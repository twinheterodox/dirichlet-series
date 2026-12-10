module

public import EvenBeta.AdmissibleRows

@[expose] public section

/-! The explicit bounds imply the exponential rates along
`n = 50j`, using one denominator cutoff for all rows. -/

namespace EvenBeta

open Filter
open scoped Topology

theorem tendsto_fifty_mul : Tendsto (fun j : ℕ ↦ 50 * j) atTop atTop := by
  exact tendsto_atTop_mono (fun j ↦ by dsimp; omega) tendsto_id

private theorem tendsto_pole_row_mul : Tendsto (fun j : ℕ ↦ 529 * j) atTop atTop := by
  exact tendsto_atTop_mono (fun j ↦ by dsimp; omega) tendsto_id

theorem eventually_admissibleHeight_le {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, admissibleHeight q j ≤ Real.exp ((logChi q + ε) * (50 * (j : ℝ))) := by
  have ha : 12 < 25 * q := by omega
  have he := eventually_rationalHeight_le (w := 12) (by decide) ha (laurentCutoff q - 12)
    (r := (r : ℝ)) (by norm_num [r]) hε
  filter_upwards [tendsto_fifty_mul.eventually he] with j hj
  refine hj.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have ht := rationalLogRate_le_logChi (m := q) (by unfold poleCutoff; exact_mod_cast ha)
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)

theorem eventually_scaledDelta_admissible_le (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (scaledDelta (34 * q) (529 * j) : ℝ) ≤
      Real.exp (((kappa : ℝ) * (Real.log 4 + (harmonic (34 * q) : ℝ)) + ε) * (50 * (j : ℝ))) := by
  let A := Real.log 4 + (harmonic (34 * q) : ℝ)
  have he := ((tendsto_log_scaledDelta_div (34 * q)).comp tendsto_pole_row_mul).eventually_lt_const
    (show A < A + ε / (kappa : ℝ) by
      apply lt_add_of_pos_right
      exact div_pos hε (by norm_num [kappa]))
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with j hj hj₀
  have hjp : (0 : ℝ) < (529 * j : ℕ) := by positivity
  have hd : (0 : ℝ) < scaledDelta (34 * q) (529 * j) := by
    exact_mod_cast scaledDelta_pos (34 * q) (529 * j)
  rw [← Real.exp_log hd]
  apply Real.exp_le_exp.mpr
  have he' := (div_lt_iff₀ hjp).mp hj
  apply he'.le.trans
  push_cast
  norm_num [kappa]
  dsimp [A]
  ring_nf
  rfl

theorem eventually_polynomial_le_exp (C : ℝ) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, C * ((j : ℝ) + 1) ^ D ≤ Real.exp (ε * (50 * (j : ℝ))) := by
  let c := max 1 C
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog := ((tendsto_log_linear_div 1 1 zero_lt_one).const_mul (D : ℝ)).add
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log c))
  simp only [one_mul, mul_zero, zero_add] at hlog
  filter_upwards [hlog.eventually_lt_const (by linarith : (0 : ℝ) < 50 * ε),
    eventually_gt_atTop (0 : ℕ)] with j hj hj₀
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj₀
  have hle : C ≤ c := le_max_right 1 C
  refine (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((j : ℝ) + 1) ^ D)).trans ?_
  nth_rw 1 [← Real.exp_log (by positivity : 0 < c * ((j : ℝ) + 1) ^ D)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
  have he : (D : ℝ) * Real.log ((j : ℝ) + 1) + Real.log c < (50 * ε) * j := by
    apply (div_lt_iff₀ hpos).mp
    rw [add_div, mul_div_assoc]
    exact hj
  linarith only [he]

noncomputable def coeffPolynomialConstant (q : ℕ) : ℝ :=
  2 ^ (34 * q + 2) * ((34 * q + 1 : ℕ) : ℝ) ^ 2 * (530 : ℝ) ^ 2 *
    (((9 * q).factorial : ℕ) : ℝ) * ((34 * q + 1 : ℕ) : ℝ) ^ (9 * q) * 51

theorem admissibleInput_coefficient_bound {q j : ℕ} (I : AdmissibleInput q j)
    {p k : ℕ} (hp : p ≤ 9 * q) (hk : k < 529 * j) (v : Fin (34 * q / 2 + 1)) :
    |(integerBetaRow (h := 9 * q) I.c (195 * j) p k (34 * q) v : ℝ)| ≤
      (scaledDelta (34 * q) (529 * j) : ℝ) *
      (coeffPolynomialConstant q * ((j : ℝ) + 1) ^ 3) *
      admissibleHeight q j * (2 : ℝ) ^ (245 * j) := by
  refine (abs_integerBetaRow_le I.c (195 * j) hp I.height_ge I.height_bound v).trans ?_
  have hd : I.b + 9 * q ≤ 34 * q := by have := I.b_le; omega
  have hD : (scaledDelta (I.b + 9 * q) k : ℝ) ≤ scaledDelta (34 * q) (529 * j) := by
    exact_mod_cast scaledDelta_le hd hk.le
  have hk' : (k : ℝ) + 1 ≤ 530 * ((j : ℝ) + 1) := by
    have he : (k : ℝ) ≤ 529 * j := by exact_mod_cast hk.le
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn : ((50 * j : ℕ) : ℝ) + 1 ≤ 51 * ((j : ℝ) + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hdl : ((I.b + 9 * q + 1 : ℕ) : ℝ) ≤ ((34 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hd)
  have hpow : (2 : ℝ) ^ (I.b + 9 * q + 2) ≤ 2 ^ (34 * q + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 195 * j + 50 * j = 245 * j by omega]
  calc
    _ ≤ (scaledDelta (34 * q) (529 * j) : ℝ) *
      (2 ^ (34 * q + 2) * ((34 * q + 1 : ℕ) : ℝ) ^ 2 *
        (530 * ((j : ℝ) + 1)) ^ 2 * (((9 * q).factorial : ℕ) : ℝ) *
        ((34 * q + 1 : ℕ) : ℝ) ^ (9 * q) * (51 * ((j : ℝ) + 1))) *
      admissibleHeight q j * 2 ^ (245 * j) := by
      have hL := (le_trans (by norm_num) I.height_ge : 0 ≤ admissibleHeight q j)
      gcongr
    _ = _ := by unfold coeffPolynomialConstant; rw [mul_pow]; ring

noncomputable def valuePolynomialConstant (q : ℕ) : ℝ :=
  2 * (25 * (q : ℝ)) * 51 * (((9 * q).factorial : ℕ) : ℝ) *
    (601 : ℝ) ^ (34 * q) * (((34 * q).factorial : ℕ) : ℝ) *
    (391 : ℝ) ^ (34 * q + 1) * (195 : ℝ) ^ 2 * tailPSeriesSum

theorem admissible_value_polynomial_bound (q j : ℕ) :
    2 * (rationalTailFactor (25 * q) (50 * j) (9 * q) (195 * j) (12 * (50 * j)) : ℝ) *
      ((195 * j : ℕ) : ℝ) ^ 2 * tailPSeriesSum ≤
      valuePolynomialConstant q * ((j : ℝ) + 1) ^ (2 * (34 * q) + 4) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have hp := tailPSeriesSum_nonneg
  have h₁ : 50 * (j : ℝ) + 1 ≤ 51 * ((j : ℝ) + 1) := by linarith
  have h₂ : 12 * (50 * (j : ℝ)) + 1 ≤ 601 * ((j : ℝ) + 1) := by linarith
  have h₃ : 2 * (195 * (j : ℝ)) + 1 ≤ 391 * ((j : ℝ) + 1) := by linarith
  have h₄ : 195 * (j : ℝ) ≤ 195 * ((j : ℝ) + 1) := by linarith
  unfold rationalTailFactor
  rw [show 25 * q + 9 * q = 34 * q by omega]
  push_cast
  calc
    _ ≤ 2 * (25 * (q : ℝ) * (51 * ((j : ℝ) + 1)) * (((9 * q).factorial : ℕ) : ℝ) *
        (601 * ((j : ℝ) + 1)) ^ (34 * q) * (((34 * q).factorial : ℕ) : ℝ) *
        (391 * ((j : ℝ) + 1)) ^ (34 * q + 1)) * (195 * ((j : ℝ) + 1)) ^ 2 * tailPSeriesSum := by
      gcongr
    _ = _ := by
      unfold valuePolynomialConstant
      simp only [mul_pow, show 2 * (34 * q) + 4 = 34 * q + (34 * q + 1) + (2 + 1) by omega, pow_add]
      ring

end EvenBeta
