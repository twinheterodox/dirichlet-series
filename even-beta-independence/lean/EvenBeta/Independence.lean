module

public import EvenBeta.AdmissibleRates

@[expose] public section

/-! Assemble the integer rows with their bounds and weak rank, then apply
the simultaneous-approximation criterion to the even beta values. -/

namespace EvenBeta

open Filter
open scoped Topology

private theorem eventually_admissible_rank_count (q : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ b ≤ 25 * q,
      4 * (195 * j) * (9 * q + 1) + 2 * b * (50 * j) + (9 * q + b + 1) * (2 * (9 * q + b)) <
        2 * (9 * q + 1) * (529 * j - (9 * q + b)) + 2 * (12 * (50 * j)) := by
  let h := 9 * q
  let d := 34 * q
  let C := (d + 1) * (2 * d) + 2 * (h + 1) * d
  filter_upwards [eventually_gt_atTop (C + d)] with j hj b hb
  have hd : h + b ≤ d := by dsimp [h, d]; omega
  have hsub : h + b ≤ 529 * j := by omega
  have hjC : C < j := by omega
  change 4 * (195 * j) * (h + 1) + 2 * b * (50 * j) + (h + b + 1) * (2 * (h + b)) <
      2 * (h + 1) * (529 * j - (h + b)) + 2 * (12 * (50 * j))
  have h₁ : 2 * b * (50 * j) ≤ 2 * (25 * q) * (50 * j) := by gcongr
  have h₂ : (h + b + 1) * (2 * (h + b)) ≤ (d + 1) * (2 * d) := by gcongr
  have h₃ : 2 * (h + 1) * (h + b) ≤ 2 * (h + 1) * d := by gcongr
  have h₄ : 4 * (195 * j) * (h + 1) + 2 * (25 * q) * (50 * j) + j ≤
      2 * (h + 1) * (529 * j) + 2 * (12 * (50 * j)) := by
    dsimp [h]
    nlinarith only [Nat.zero_le (q * j), Nat.zero_le j]
  rw [Nat.mul_sub]
  dsimp [C] at hjC
  omega

private theorem eventually_coeff_majorant (q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ I : AdmissibleInput q j, ∀ p ≤ 9 * q, ∀ k < 529 * j, ∀ v,
      |(integerBetaRow (h := 9 * q) I.c (195 * j) p k (34 * q) v : ℝ)| ≤
      Real.exp ((logCoeffRate q + ε) * (50 * (j : ℝ))) := by
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [eventually_admissibleHeight_le hq hδ, eventually_scaledDelta_admissible_le q hδ,
    eventually_polynomial_le_exp (coeffPolynomialConstant q) 3 hδ] with j hH hD hP
  intro I p hp k hk v
  apply (admissibleInput_coefficient_bound I hp hk v).trans
  have h2 : (2 : ℝ) ^ (245 * j) ≤ Real.exp (((kappa : ℝ) * Real.log 2) * (50 * (j : ℝ))) := by
    have hpw : (2 : ℝ) ^ (245 * j) = Real.exp (Real.log 2 * ((245 * j : ℕ) : ℝ)) := by
      rw [Real.exp_mul, Real.rpow_natCast, Real.exp_log (by norm_num)]
    rw [hpw]
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    push_cast
    norm_num [kappa]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hlog]
  have hL := (le_trans (by norm_num) I.height_ge : 0 ≤ admissibleHeight q j)
  have hC : 0 ≤ coeffPolynomialConstant q := by unfold coeffPolynomialConstant; positivity
  calc
    _ ≤ Real.exp (((kappa : ℝ) * (Real.log 4 + (harmonic (34 * q) : ℝ)) + ε / 3) *
          (50 * (j : ℝ))) * Real.exp ((ε / 3) * (50 * (j : ℝ))) *
        Real.exp ((logChi q + ε / 3) * (50 * (j : ℝ))) *
        Real.exp (((kappa : ℝ) * Real.log 2) * (50 * (j : ℝ))) := by
      gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold logCoeffRate
      have h8 : Real.log 8 = Real.log 4 + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hp' : 0 ≤ ((r : ℝ) + 1) * Real.log (3 / 2) * (50 * (j : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num [r]) (Real.log_nonneg (by norm_num))) (by positivity)
      rw [h8]
      linarith only [hp']

private theorem eventually_value_majorant (q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ I : AdmissibleInput q j, ∀ p ≤ 9 * q, ∀ k < 529 * j,
      2 * (195 * j) + 1 ≤ k →
      |∑ v : Fin (34 * q / 2 + 1),
        (integerBetaRow (h := 9 * q) I.c (195 * j) p k (34 * q) v : ℝ) * betaTarget (34 * q) v| ≤
      Real.exp ((logValueRate q + ε) * (50 * (j : ℝ))) := by
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [eventually_admissibleHeight_le hq hδ, eventually_scaledDelta_admissible_le q hδ,
    eventually_polynomial_le_exp (valuePolynomialConstant q) (2 * (34 * q) + 4) hδ,
    eventually_gt_atTop (0 : ℕ)] with j hH hD hP hj
  intro I p hp k hk hk₀
  apply (admissibleInput_value_bound hj I hp hk₀ hk).trans
  have hr : (0 : ℝ) < (r : ℝ) := by norm_num [r]
  have hL := (le_trans (by norm_num) I.height_ge : 0 ≤ admissibleHeight q j)
  have hseries := tailPSeriesSum_nonneg
  have hpoly := (admissible_value_polynomial_bound q j).trans hP
  calc
    _ ≤ Real.exp (((kappa : ℝ) * (Real.log 4 + (harmonic (34 * q) : ℝ)) + ε / 3) *
          (50 * (j : ℝ))) * Real.exp ((ε / 3) * (50 * (j : ℝ))) *
        Real.exp ((logChi q + ε / 3) * (50 * (j : ℝ))) *
        Real.exp ((529 * j : ℕ) : ℝ) / (r : ℝ) ^ (laurentCutoff q * (50 * j)) := by
      gcongr
    _ = _ := by
      have hrw : (r : ℝ) ^ (laurentCutoff q * (50 * j)) =
          Real.exp (Real.log (r : ℝ) * ((laurentCutoff q * (50 * j) : ℕ) : ℝ)) := by
        rw [Real.exp_mul, Real.rpow_natCast, Real.exp_log hr]
      rw [hrw, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      unfold logValueRate
      push_cast
      norm_num [kappa]
      ring

private abbrev RowIndices (q j : ℕ) := Fin (9 * q + 1) × Fin (529 * j)

private noncomputable def rowsAt (q : ℕ) (hq : 0 < q) (hΩ : 12 ≤ laurentCutoff q) (j : ℕ)
    (i : RowIndices q j) (v : Fin (34 * q / 2 + 1)) : ℤ :=
  if hk : 2 * (195 * j) + 1 ≤ i.2.val then
    let I := admissibleInput q j hq (by have := i.2.isLt; omega) hΩ
    integerBetaRow (h := 9 * q) I.c (195 * j) i.1.val i.2.val (34 * q) v
  else 0

/-- The actual integer forms required by the criterion. -/
@[no_expose] noncomputable def evenBetaForms (q : ℕ) (hq : 0 < q) (hΩ : 12 ≤ laurentCutoff q) :
    ExponentialForms (34 * q) (logCoeffRate q) (logValueRate q) where
  indices := map (fun j : ℕ ↦ 50 * j) atTop
  nonempty := inferInstance
  unbounded := tendsto_fifty_mul
  rowCount := fun n ↦ Fintype.card (RowIndices q (n / 50))
  rows := fun n i v ↦ rowsAt q hq hΩ (n / 50) ((Fintype.equivFin _).symm i) v
  coefficient_bound := by
    intro ε hε
    apply eventually_map.mpr
    filter_upwards [eventually_coeff_majorant q hq hε] with j hj
    have he : 50 * j / 50 = j := by omega
    rw [he]
    intro i v
    let u : RowIndices q j := (Fintype.equivFin _).symm i
    have hp : u.1.val ≤ 9 * q := Nat.le_of_lt_succ u.1.isLt
    change |(rowsAt q hq hΩ j u v : ℝ)| ≤ _
    unfold rowsAt
    split
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hj _ _ hp _ u.2.isLt v
    · simpa using Real.exp_nonneg ((logCoeffRate q + ε) * ((50 * j : ℕ) : ℝ))
  value_bound := by
    intro ε hε
    apply eventually_map.mpr
    filter_upwards [eventually_value_majorant q hq hε] with j hj
    have he : 50 * j / 50 = j := by omega
    rw [he]
    intro i
    let u : RowIndices q j := (Fintype.equivFin _).symm i
    have hp : u.1.val ≤ 9 * q := Nat.le_of_lt_succ u.1.isLt
    change |∑ v, (rowsAt q hq hΩ j u v : ℝ) * betaTarget (34 * q) v| ≤ _
    by_cases hk : 2 * (195 * j) + 1 ≤ u.2.val
    · simpa only [rowsAt, dite_eq_left hk, Nat.cast_mul, Nat.cast_ofNat] using
        hj (admissibleInput q j hq (by have := u.2.isLt; omega) hΩ) _ hp _ u.2.isLt hk
    · simpa [rowsAt, hk] using Real.exp_nonneg ((logValueRate q + ε) * ((50 * j : ℕ) : ℝ))
  weak_rank := by
    apply eventually_map.mpr
    filter_upwards [eventually_admissible_rank_count q, eventually_gt_atTop (0 : ℕ)] with j hcount hj
    have he : 50 * j / 50 = j := by omega
    rw [he]
    intro x hx
    let I := admissibleInput q j hq hj hΩ
    apply weak_rank_integerBetaRow I.c I.bpos (by omega) (by omega) I.highest I.laurent_zero
      (hcount I.b I.b_le) x
    intro p hp k hk₀ hk
    let u : RowIndices q j := (⟨p, by omega⟩, ⟨k, hk⟩)
    have hz := hx ((Fintype.equivFin _) u)
    simpa only [Equiv.symm_apply_apply, rowsAt, u, dite_eq_left hk₀] using hz

/-- Theorem 1 of *Linear independence of even Dirichlet beta values*. -/
theorem even_beta_independence :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (21 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) ≤
        (evenBetaDimension s : ℝ) := by
  apply even_beta_independence_of_linear_forms
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_laurentCutoff_ge] with q hq hΩ
  exact ⟨evenBetaForms q hq hΩ⟩

end EvenBeta
