module

public import AsymptoticBeta.TailArithmetic
public import Mathlib.Analysis.Real.Pi.Leibniz

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Topology
variable {n s q : ℕ}

def gridTerm (q : ℕ) (c : Table n s) (l : ℕ) : ℝ :=
  (-1 : ℝ)^l * (value c (point q l) : ℝ)

def betaLimit (s : ℕ) : ℝ := if s = 1 then Real.pi/4 else beta s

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

def scaled (q : ℕ) (c : Table n s) (i : Pole n) (j : Fin s) := c i j * (q:ℚ)^ord j

private theorem gridTerm_expansion (hp : 0 < q) (hq : 4 ∣ q) (c : Table n s) (l : ℕ) :
    gridTerm q c l = ∑ i, ∑ j, (scaled q c i j : ℝ) * betaTerm (ord j) (i.val*(q/2)+l) := by
  simp only [gridTerm,value,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (point q l),← point_shift hp hq,point,div_pow,div_div_eq_mul_div,scaled,betaTerm,
    pow_add, pow_mul,← pow_mul, mul_comm i.val (q/2), pow_mul, (half_even hq).neg_one_pow,one_pow,one_mul]
  push_cast
  ring

def rowForm (q : ℕ) (c : Table n s) :=
  (rowConstant q c:ℝ) + ∑ j, ((∑ i, scaled q c i j : ℚ) : ℝ) * betaLimit (ord j)

theorem tendsto_expansion (hq : 0 < q) (hd : 4 ∣ q) (c : Table n s) :
    Tendsto (fun N ↦ ∑ l ∈ range N, gridTerm q c l) atTop (𝓝 (rowForm q c)) := by
  unfold rowForm
  have hp (i : Pole n) (j : Fin s) :=
    (tendsto_shifted_beta (ord_pos j) (i.val*(q/2))).const_mul (scaled q c i j:ℝ)
  have hs := tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum univ fun j _ ↦ hp i j
  have he : (∑ i, ∑ j, (scaled q c i j : ℝ) *
      (betaLimit (ord j) - ∑ l ∈ range (i.val*(q/2)), betaTerm (ord j) l)) =
      (rowConstant q c : ℝ) + ∑ j, ((∑ i, scaled q c i j : ℚ) : ℝ) * betaLimit (ord j) := by
    simp only [mul_sub, sum_sub_distrib, Rat.cast_sum, sum_mul]
    rw [sum_comm (f := fun i j ↦ (scaled q c i j : ℝ) * betaLimit (ord j)), sub_eq_add_neg, add_comm]
    simp only [rowConstant, scaled, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, betaTerm]
  rw [← he]
  refine hs.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [gridTerm_expansion hq hd, mul_sum]
  rw [sum_comm (s := range N)]
  exact sum_congr rfl fun _ _ ↦ sum_comm

end AsymptoticBeta
