module

public import EvenBetaCounts.MidpointIntegral
public import EvenBetaCounts.RowIntegrality
public import EvenBetaCounts.MidpointKernels

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory Finset
open scoped Topology

noncomputable section

def sidePi (a : ℝ) : ℝ := if 0 < a then Real.pi else -Real.pi

def mixedPole (a d : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ((verticalLine a y)⁻¹ ^ k * (verticalLine d y)⁻¹).re

theorem continuous_verticalLine (a : ℝ) : Continuous (verticalLine a) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem continuous_mixedPole {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (k : ℕ) :
    Continuous (mixedPole a d k) :=
  Complex.continuous_re.comp ((((continuous_verticalLine a).inv₀ (line_ne_zero ha)).pow k).mul
    ((continuous_verticalLine d).inv₀ (line_ne_zero hd)))

private theorem mixedPole_succ {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (had : a ≠ d)
    (k : ℕ) (y : ℝ) :
    mixedPole a d (k+1) y = (mixedPole a d k y - poleOnLine a (k+1) y) / (a-d) := by
  have hz := line_ne_zero ha y
  have hw := line_ne_zero hd y
  have he : ((a-d : ℝ) : ℂ) = verticalLine a y - verticalLine d y := by
    simp [verticalLine]
  have hn : ((a-d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr had)
  unfold mixedPole poleOnLine
  rw [← Complex.sub_re, ← Complex.div_ofReal_re]
  congr 1
  rw [eq_div_iff hn, he, pow_succ]
  field_simp

/-- Integrating a partial fraction against a simple pole on the midpoint line. -/
theorem tendsto_mixedPole_integral {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (had : a ≠ d) (k : ℕ) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, mixedPole a d k y) atTop
      (𝓝 ((sidePi d - (if k = 0 then 0 else sidePi a)) / (a-d)^k)) := by
  induction k with
  | zero =>
    simpa [mixedPole, poleOnLine, sidePi] using tendsto_poleOnLine_integral hd (show 0 < 1 by decide)
  | succ k ih =>
    have h := (ih.sub (tendsto_poleOnLine_integral ha (Nat.succ_pos k))).div_const (a-d)
    have he : ((sidePi d - (if k = 0 then 0 else sidePi a)) / (a-d)^k -
        (if k+1 = 1 then sidePi a else 0)) / (a-d) =
        (sidePi d - (if k+1 = 0 then 0 else sidePi a)) / (a-d)^(k+1) := by
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm]
    unfold sidePi at *
    rw [he] at h
    refine h.congr fun T ↦ ?_
    simp only [mixedPole_succ ha hd had k, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub
      ((continuous_mixedPole ha hd k).intervalIntegrable _ _)
      ((continuous_poleOnLine ha (k+1)).intervalIntegrable _ _)]

/-- A symmetric improper integral, with continuity retained for finite linear combinations. -/
structure LineLimit (f : ℝ → ℝ) (v : ℝ) : Prop where
  continuous : Continuous f
  tendsto : Tendsto (fun T : ℝ ↦ ∫ y in -T..T, f y) atTop (𝓝 v)

namespace LineLimit

variable {f g : ℝ → ℝ} {v w : ℝ}

theorem congr (h : LineLimit f v) (hf : ∀ y, f y = g y) (hv : v = w) : LineLimit g w :=
  funext hf ▸ hv ▸ h

theorem const_mul (h : LineLimit f v) (c : ℝ) :
    LineLimit (fun y ↦ c * f y) (c * v) := by
  refine ⟨h.continuous.const_mul c, (h.tendsto.const_mul c).congr fun T ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul]

theorem add (h : LineLimit f v) (h' : LineLimit g w) :
    LineLimit (fun y ↦ f y + g y) (v + w) := by
  refine ⟨h.continuous.add h'.continuous, (h.tendsto.add h'.tendsto).congr fun T ↦ ?_⟩
  rw [intervalIntegral.integral_add (h.continuous.intervalIntegrable _ _)
    (h'.continuous.intervalIntegrable _ _)]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {V : ι → ℝ}
    (h : ∀ i ∈ s, LineLimit (F i) (V i)) :
    LineLimit (fun y ↦ ∑ i ∈ s, F i y) (∑ i ∈ s, V i) := by
  refine ⟨continuous_finsetSum _ fun i hi ↦ (h i hi).continuous,
    (tendsto_finsetSum s fun i hi ↦ (h i hi).tendsto).congr fun T ↦ ?_⟩
  rw [intervalIntegral.integral_finsetSum
    (fun i hi ↦ (h i hi).continuous.intervalIntegrable _ _)]

end LineLimit

variable {S : ℕ}

def polePart (u : Fin S → ℚ) (a y : ℝ) : ℂ :=
  ∑ j, (u j : ℂ) * (verticalLine a y)⁻¹ ^ (S-j.val)

def polePartAt (u : Fin S → ℚ) (x : ℝ) : ℝ :=
  ∑ j, (u j : ℝ) / x ^ (S-j.val)

def midpointValue (c : Pole 1 → Fin S → ℚ) (y : ℝ) : ℂ :=
  polePart (c 0) (-2) y + polePart (c 1) 2 y

theorem polePart_lineLimit (u : Fin S → ℚ) {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (had : a ≠ d) :
    LineLimit (fun y ↦ (polePart u a y * (verticalLine d y)⁻¹).re)
      ((sidePi d - sidePi a) * polePartAt u (a-d)) := by
  have h (j : Fin S) : LineLimit (mixedPole a d (S-j.val))
      ((sidePi d - sidePi a) / (a-d)^(S-j.val)) := by
    refine ⟨continuous_mixedPole ha hd _, ?_⟩
    simpa only [(Nat.sub_pos_of_lt j.isLt).ne', ite_false] using
      tendsto_mixedPole_integral ha hd had (S-j.val)
  refine (LineLimit.sum univ (fun j _ ↦ (h j).const_mul (u j : ℝ))).congr ?_ ?_
  · intro y
    simp only [polePart, Finset.sum_mul, Complex.re_sum, mul_assoc, mixedPole,
      Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
  · rw [polePartAt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

def gridShift (b k : ℕ) : ℝ := 2 - (oddGridDistance b k : ℝ)

theorem gridShift_ne_zero {b : ℕ} (hb : 0 < b) (k : ℕ) : gridShift b k ≠ 0 := by
  unfold gridShift oddGridDistance
  push_cast
  apply sub_ne_zero.mpr
  intro h
  have hh := (eq_div_iff (Nat.cast_ne_zero (R := ℝ) |>.mpr hb.ne')).mp h
  have : 2*b = 2*k+1 := by exact_mod_cast hh
  omega

theorem oddGridDistance_pos {b : ℕ} (hb : 0 < b) (k : ℕ) :
    0 < (oddGridDistance b k : ℝ) := by
  unfold oddGridDistance
  positivity

theorem midpoint_grid_lineLimit {B r b k : ℕ} (hb : 0 < b) (hbB : b ≤ B) (hk : k < 2*b)
    {W : Polynomial ℚ} {c : Pole 1 → Fin S → ℚ} (hc : IsPoleExpansion B r S 1 W c) :
    LineLimit (fun y ↦ (midpointValue c y * (verticalLine (gridShift b k) y)⁻¹).re)
      (-2 * Real.pi * polePartAt (c 1) (oddGridDistance b k)) := by
  let q : ℝ := oddGridDistance b k
  have hq : 0 < q := oddGridDistance_pos hb k
  have hq' : q < 4 := by
    dsimp [q, oddGridDistance]
    push_cast
    apply (div_lt_iff₀ (by positivity : 0 < (b : ℝ))).mpr
    exact_mod_cast (show 2*k+1 < 4*b by omega)
  have hz : polePartAt (c 0) (q-4) + polePartAt (c 1) q = 0 := by
    have hh := eval_grid_zero hb hbB (show 2*k+1 ≤ 4*b*1 by omega) (le_refl 1)
      (show Odd (2*k+1) from ⟨k, rfl⟩) hc
    rw [Fin.sum_univ_two] at hh
    have he := congrArg (Rat.cast : ℚ → ℝ) hh
    norm_num [polePartAt, q, oddGridDistance, sub_eq_add_neg] at he ⊢
    exact he
  have hd := gridShift_ne_zero hb k
  have ha : (-2 : ℝ) ≠ gridShift b k := by change -2 ≠ 2-q; linarith
  have ha' : (2 : ℝ) ≠ gridShift b k := by change 2 ≠ 2-q; linarith
  refine ((polePart_lineLimit (c 0) (by norm_num) hd ha).add
    (polePart_lineLimit (c 1) (by norm_num) hd ha')).congr ?_ ?_
  · intro y
    rw [midpointValue, add_mul, Complex.add_re]
  · rw [show -2 - gridShift b k = q-4 by change -2 - (2-q) = q-4; ring,
      show 2 - gridShift b k = q by change 2 - (2-q) = q; ring,
      show sidePi (-2) = -Real.pi by norm_num [sidePi],
      show sidePi 2 = Real.pi by norm_num [sidePi],
      eq_neg_of_add_eq_zero_left hz]
    change _ = -2 * Real.pi * polePartAt (c 1) q
    ring

end

end EvenBetaCounts
