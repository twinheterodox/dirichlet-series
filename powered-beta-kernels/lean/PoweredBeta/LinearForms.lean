module

public import PoweredBeta.Differentiation
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace PoweredBeta

open Finset Filter
open scoped Topology

def indices (m s : ℕ) : Finset ℕ :=
  Finset.Icc (m / 2 + 1) (s / 2)

theorem mem_indices {j m s : ℕ} :
    j ∈ indices m s ↔ m < 2 * j ∧ 2 * j ≤ s := by
  rw [indices, Finset.mem_Icc]
  omega

def gridPoint (b l : ℕ) : ℚ := (2 * (l : ℚ) + 1) / b

def rowConstant {a n : ℕ} (m b : ℕ) (c : Pole n → Fin a → ℚ) : ℚ :=
  -∑ h, ∑ j, (-1 : ℚ)^h.val * derived m c h j * (b : ℚ)^order m j *
    ∑ l ∈ range (h.val*b), (-1 : ℚ)^l / (2 * (l : ℚ) + 1)^order m j

/-- Extend the coefficient by zero outside the range of differentiated orders. -/
def rho {a n : ℕ} (m : ℕ) (c : Pole n → Fin a → ℚ) (s : ℕ) : ℚ :=
  if h : a + m - 1 - s < a ∧ s ≤ a + m - 1 then
    ∑ i, (-1 : ℚ)^i.val * derived m c i ⟨a + m - 1 - s, h.1⟩
  else 0

theorem rho_order {a n m : ℕ} (hm : 0 < m) (c : Pole n → Fin a → ℚ) (j : Fin a) :
    rho m c (order m j) = ∑ i, (-1 : ℚ)^i.val * derived m c i j := by
  have h := order_bounds hm j
  have hj : a + m - 1 - order m j = j.val := by unfold order; omega
  rw [rho, dite_eq_left (show a + m - 1 - order m j < a ∧ _ from ⟨by omega, h.2⟩)]
  simp only [hj]

theorem order_of_mem {a m r : ℕ} (hm : 0 < m) (hr : r ∈ indices m (a + m - 1)) :
    ∃ j : Fin a, order m j = 2*r := by
  have h := mem_indices.mp hr
  refine ⟨⟨a + m - 1 - 2*r, by omega⟩, ?_⟩
  dsimp only [order]
  omega

noncomputable def gridTerm {a n : ℕ} (m b : ℕ) (c : Pole n → Fin a → ℚ) (l : ℕ) : ℝ :=
  (-1 : ℝ)^l * (valueAt m c (gridPoint b l) : ℝ)

private noncomputable def betaLimit (s : ℕ) : ℝ := if s = 1 then Real.pi/4 else beta s

private noncomputable def betaTerm (s k : ℕ) : ℝ :=
  (-1 : ℝ)^k / (2 * (k : ℝ) + 1)^s

private theorem tendsto_beta {s : ℕ} (hs : 0 < s) :
    Tendsto (fun N ↦ ∑ l ∈ range N, betaTerm s l) atTop (𝓝 (betaLimit s)) := by
  by_cases h : s = 1
  · subst s
    simpa only [betaLimit, betaTerm, pow_one, ite_true] using Real.tendsto_sum_pi_div_four
  have ha : Summable (betaTerm s) := by
    have ht := (summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)^s) 1).mpr
      ((Real.summable_one_div_nat_pow (p := s)).mpr (by omega))
    apply ht.of_norm_bounded
    intro k
    simp only [betaTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  rw [betaLimit, ite_eq_right h]
  exact ha.tendsto_sum_tsum_nat

private theorem tendsto_shifted_beta {s : ℕ} (hs : 0 < s) (h : ℕ) :
    Tendsto (fun N ↦ ∑ l ∈ range N, betaTerm s (h + l))
      atTop (𝓝 (betaLimit s - ∑ l ∈ range h, betaTerm s l)) := by
  refine (((tendsto_beta hs).comp (tendsto_add_atTop_nat h)).sub_const _).congr'
    (Eventually.of_forall fun N ↦ ?_)
  simp only [Function.comp_apply, Nat.add_comm N h, sum_range_add, add_sub_cancel_left]

private def scaled {a n : ℕ} (m b : ℕ) (c : Pole n → Fin a → ℚ) (i : Pole n) (j : Fin a) : ℚ :=
  (-1 : ℚ)^i.val * derived m c i j * (b : ℚ)^order m j

private theorem gridTerm_expansion {a n m b : ℕ} (hb : Odd b)
    (c : Pole n → Fin a → ℚ) (l : ℕ) :
    gridTerm m b c l =
    ∑ i, ∑ j, (scaled m b c i j : ℝ) * betaTerm (order m j) (i.val*b + l) := by
  have hb0 := hb.pos
  simp only [gridTerm, valueAt, Rat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hg : gridPoint b l - polePoint i = (2 * ((i.val*b+l : ℕ) : ℚ) + 1)/b := by
    unfold gridPoint polePoint
    push_cast
    field_simp
    ring
  rw [hg, div_pow, div_div_eq_mul_div, scaled, betaTerm, pow_add, pow_mul]
  push_cast
  have he : (-1 : ℝ)^i.val * ((-1 : ℝ)^i.val)^b = 1 := by
    rw [← pow_mul, mul_comm i.val b, pow_mul, hb.neg_one_pow, ← pow_add]
    exact (show Even (i.val+i.val) from ⟨_, rfl⟩).neg_one_pow
  linear_combination - ((-1 : ℝ)^l * (derived m c i j : ℝ) * (b : ℝ)^order m j /
    (2 * ((i.val : ℝ)*b+l) + 1)^order m j) * he

private theorem tendsto_expansion {a n m b : ℕ} (hm : 0 < m) (hb : Odd b)
    (c : Pole n → Fin a → ℚ) :
    Tendsto (fun N ↦ ∑ l ∈ range N, gridTerm m b c l) atTop
      (𝓝 ((rowConstant m b c : ℝ) +
        ∑ j, ((∑ i, scaled m b c i j : ℚ) : ℝ) * betaLimit (order m j))) := by
  have hp (i : Pole n) (j : Fin a) :=
    (tendsto_shifted_beta (hm.trans_le (order_bounds hm j).1) (i.val*b)).const_mul
      (scaled m b c i j : ℝ)
  have hs := tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum univ fun j _ ↦ hp i j
  have he : (∑ i, ∑ j, (scaled m b c i j : ℝ) *
      (betaLimit (order m j) - ∑ l ∈ range (i.val*b), betaTerm (order m j) l)) =
      (rowConstant m b c : ℝ) + ∑ j, ((∑ i, scaled m b c i j : ℚ) : ℝ) * betaLimit (order m j) := by
    simp only [mul_sub, sum_sub_distrib, Rat.cast_sum, sum_mul]
    rw [sum_comm (f := fun i j ↦ (scaled m b c i j : ℝ) * betaLimit (order m j)), sub_eq_add_neg, add_comm]
    simp only [rowConstant, scaled, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, betaTerm]
  rw [← he]
  refine hs.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [gridTerm_expansion hb, mul_sum]
  rw [sum_comm (s := range N)]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Ordinary partial sums are used here because the exponent-one series
can converge conditionally. Its coefficient vanishes by reflection. -/
theorem tendsto_gridTerm {m a n b : ℕ} (hm : Odd m) (hn : Even n)
    (hb : Odd b) {W : Polynomial ℚ} (hw : W.comp (Polynomial.C (-2*(n:ℚ)) - Polynomial.X) = Polynomial.C ((-1 : ℚ)^a) * W)
    {c : Pole n → Fin a → ℚ} (hc : Expands W c) :
    Tendsto (fun N ↦ ∑ l ∈ range N, gridTerm m b c l) atTop
      (𝓝 ((rowConstant m b c : ℝ) + ∑ r ∈ indices m (a+m-1),
        (b : ℝ)^(2*r) * (rho m c (2*r) : ℝ) * beta (2*r))) := by
  have hs := tendsto_expansion hm.pos hb c
  suffices he : (∑ j, ((∑ i, scaled m b c i j : ℚ) : ℝ) * betaLimit (order m j)) =
      ∑ r ∈ indices m (a+m-1), (b : ℝ)^(2*r) * (rho m c (2*r) : ℝ) * beta (2*r) by
    rwa [he] at hs
  let J := (univ : Finset (Fin a)).filter fun j ↦ Even (order m j)
  have hj (j : Fin a) : j ∈ J ↔ Even (order m j) := by simp [J]
  have hsum (j : Fin a) : ∑ i, scaled m b c i j =
      (b : ℚ)^order m j * rho m c (order m j) := by
    rw [rho_order hm.pos, mul_comm, sum_mul]
    rfl
  have hsub : (∑ j ∈ J, ((∑ i, scaled m b c i j : ℚ) : ℝ) * betaLimit (order m j)) =
      ∑ j, ((∑ i, scaled m b c i j : ℚ) : ℝ) * betaLimit (order m j) := by
    apply sum_subset (filter_subset _ _)
    intro j _ h
    have ho := Nat.not_even_iff_odd.mp (mt (hj j).mpr h)
    rw [hsum, rho_order hm.pos, derived_odd_zero hm hn hw hc j ho,
      mul_zero, Rat.cast_zero, zero_mul]
  rw [← hsub]
  apply sum_bij (fun j _ ↦ order m j / 2)
  · intro j h
    have he := Nat.even_iff.mp ((hj j).mp h)
    have ho := Nat.odd_iff.mp hm
    have hd := order_bounds hm.pos j
    rw [mem_indices]
    omega
  · intro i hi j hj' he
    have hi' := Nat.even_iff.mp ((hj i).mp hi)
    have hj'' := Nat.even_iff.mp ((hj j).mp hj')
    apply Fin.ext
    unfold order at *
    omega
  · intro r hr
    obtain ⟨j, he⟩ := order_of_mem hm.pos hr
    exact ⟨j, (hj j).mpr (he.symm ▸ even_two_mul r), by omega⟩
  · intro j h
    have he := Nat.even_iff.mp ((hj j).mp h)
    rw [hsum, show 2 * (order m j / 2) = order m j by omega, betaLimit,
      ite_eq_right (by omega : order m j ≠ 1), Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]


/-- In x-coordinates we take the Taylor coefficient of degree 2q. This
divides the derivative by (2q)!, a fixed nonzero rational multiplier. -/
theorem powered_expansion {q n : ℕ} (hn : Even n) {W : Polynomial ℚ}
    (hw : W.comp (Polynomial.C (-2*(n:ℚ)) - Polynomial.X) = Polynomial.C ((-1 : ℚ)^(35*q)) * W)
    {c : Pole n → Fin (35*q) → ℚ} (hc : Expands W c) :
    Tendsto (fun N ↦ ∑ l ∈ range N, gridTerm (2*q+1) 1 c l) atTop
      (𝓝 ((rowConstant (2*q+1) 1 c : ℝ) +
        ∑ r ∈ targets q, (rho (2*q+1) c (2*r) : ℝ) * beta (2*r))) := by
  have he : indices (2*q+1) (35*q+(2*q+1)-1) = targets q := by
    ext j
    rw [mem_indices, targets, mem_Icc]
    omega
  simpa only [he, Nat.cast_one, one_pow, one_mul] using
    tendsto_gridTerm (show Odd (2*q+1) from ⟨q, rfl⟩) hn (show Odd 1 by decide) hw hc

end PoweredBeta
