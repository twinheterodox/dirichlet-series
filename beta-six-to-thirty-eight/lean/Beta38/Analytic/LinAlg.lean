module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/LinAlg.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Mathlib

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open MeasureTheory

theorem det_le_of_rowcol {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u v : Fin k → ℝ) (_hu : ∀ i, 0 ≤ u i) (_hv : ∀ j, 0 ≤ v j)
    (hA : ∀ i j, |A i j| ≤ u i * v j) :
    |A.det| ≤ (Nat.factorial k : ℝ) * (∏ i, u i) * (∏ j, v j) := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), (∏ i, u i) * (∏ j, v j) := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, Finset.abs_prod]
      calc
        _ ≤ ∏ i, u (σ i) * v i :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA _ _)
        _ = _ := by rw [Finset.prod_mul_distrib, Equiv.prod_comp]
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

theorem det_rectangular_expansion {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (B : Matrix (Fin n) (Fin k) K) :
    (A * B).det = ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
    Finset.mul_sum, Fintype.piFinset_univ, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem det_submatrix_noninjective {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (f : Fin k → Fin d) (hf : ¬Function.Injective f) : (A.submatrix id f).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
  apply Matrix.det_zero_of_column_eq hne
  intro l
  simp [hij]

theorem selected_sum_le_total {N k : ℕ} (r : Fin k ↪ Fin N) :
    (∑ i, (r i).val) ≤ ∑ j : Fin N, j.val := by
  classical
  have h : (∑ j ∈ Finset.univ.map r, j.val) ≤ ∑ j : Fin N, j.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simpa using h

theorem total_sum_le_selected_add_omitted {N k : ℕ} (r : Fin k ↪ Fin N) :
    (∑ j : Fin N, j.val) ≤ (∑ i, (r i).val) + (N - k) * N := by
  classical
  let S := Finset.univ.map r
  have hS : S.card = k := by simp [S]
  have hpart := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := fun j : Fin N => j.val)
    (Finset.subset_univ _)
  have hcard : (Finset.univ \ S).card = N - k := by rw [Finset.card_sdiff]; simp [hS]
  have hb : (∑ j ∈ Finset.univ \ S, j.val) ≤ (N - k) * N := by
    calc
      _ ≤ ∑ j ∈ Finset.univ \ S, N := Finset.sum_le_sum (fun j _ => j.isLt.le)
      _ = _ := by simp [hcard]
  have hsum : (∑ j ∈ S, j.val) = ∑ i, (r i).val := by simp [S]
  rw [hsum] at hpart
  omega

theorem selected_sum_difference_bound {N k : ℕ} (r c : Fin k ↪ Fin N) :
    (∑ i, (c i).val) - (∑ i, (r i).val) ≤ (N - k) * N := by
  have h1 := selected_sum_le_total c
  have h2 := total_sum_le_selected_add_omitted r
  omega

theorem upper_triangular_selected_product_bound {N k : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsUpperTriangular)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (ht : ∀ i j, i ≤ j → |T i j| ≤ B * D ^ (j.val - i.val))
    (r c : Fin k ↪ Fin N) :
    |∏ i, T (r i) (c i)| ≤ B ^ k * D ^ ((N - k) * N) := by
  classical
  rw [Finset.abs_prod]
  by_cases hle : ∀ i, r i ≤ c i
  · calc
      _ ≤ ∏ i, B * D ^ ((c i).val - (r i).val) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ht _ _ (hle i))
      _ = B ^ k * D ^ ((∑ i, (c i).val) - (∑ i, (r i).val)) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
        have hsub : (∑ i, ((c i).val - (r i).val)) = (∑ i, (c i).val) - (∑ i, (r i).val) :=
          Finset.sum_tsub_distrib _ (fun i _ => hle i)
        rw [hsub]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hD (selected_sum_difference_bound r c)) (pow_nonneg hB _)
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    have hz : ∏ j : Fin k, |T (r j) (c j)| = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hT hi, abs_zero]
    rw [hz]
    positivity

def transferFactor (N k : ℕ) (B D : ℝ) : ℝ := (N : ℝ) ^ k * B ^ k * D ^ ((N - k) * N)

theorem det_right_triangular_transfer {N k : ℕ}
    (A : Matrix (Fin k) (Fin N) ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsUpperTriangular)
    (B D H : ℝ) (hB : 0 ≤ B) (hD : 1 ≤ D) (hH : 0 ≤ H)
    (ht : ∀ i j, i ≤ j → |T i j| ≤ B * D ^ (j.val - i.val))
    (hA : ∀ f : Fin k ↪ Fin N, |(A.submatrix id f).det| ≤ H)
    (c : Fin k ↪ Fin N) :
    |(A * T.submatrix id c).det| ≤ H * transferFactor N k B D := by
  classical
  rw [det_rectangular_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ f : Fin k → Fin N, H * (B ^ k * D ^ ((N - k) * N)) := by
      apply Finset.sum_le_sum
      intro f _
      by_cases hf : Function.Injective f
      · rw [abs_mul]
        apply mul_le_mul (hA ⟨f, hf⟩) _ (abs_nonneg _) hH
        exact upper_triangular_selected_product_bound T hT B D hB hD ht ⟨f, hf⟩ c
      · rw [det_submatrix_noninjective A f hf, zero_mul, abs_zero]
        positivity
    _ = _ := by simp [transferFactor]; ring

theorem gram_triangular_transfer {N k : ℕ}
    (A T : Matrix (Fin N) (Fin N) ℝ) (hT : T.IsUpperTriangular)
    (B D H : ℝ) (hB : 0 ≤ B) (hD : 1 ≤ D) (hH : 0 ≤ H)
    (ht : ∀ i j, i ≤ j → |T i j| ≤ B * D ^ (j.val - i.val))
    (hA : ∀ r c : Fin k ↪ Fin N, |(A.submatrix r c).det| ≤ H)
    (r c : Fin k ↪ Fin N) :
    |((T.transpose * A * T).submatrix r c).det| ≤ H * (transferFactor N k B D) ^ 2 := by
  classical
  let U := (T.submatrix id r).transpose * A
  have hU : ∀ f : Fin k ↪ Fin N, |(U.submatrix id f).det| ≤ H * transferFactor N k B D := by
    intro f
    have he : (U.submatrix id f).transpose = (A.submatrix id f).transpose * T.submatrix id r := by
      ext i j
      simp [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, mul_comm]
    rw [← Matrix.det_transpose, he]
    apply det_right_triangular_transfer _ T hT B D H hB hD hH ht _ r
    intro g
    have he' : ((A.submatrix id f).transpose.submatrix id g) = (A.submatrix g f).transpose := rfl
    rw [he', Matrix.det_transpose]
    exact hA g f
  have he : (T.transpose * A * T).submatrix r c = U * T.submatrix id c := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, mul_comm]
  rw [he]
  have hF : 0 ≤ transferFactor N k B D := by
    unfold transferFactor
    have : 0 ≤ D := by linarith
    positivity
  have h := det_right_triangular_transfer U T hT B D
    (H * transferFactor N k B D) hB hD (mul_nonneg hH hF) ht hU c
  convert h using 1; ring

section CS

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem weighted_cauchy_schwarz (a b c : α → ℂ)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ)
    (hA : Integrable (fun x => ‖a x‖ ^ 2 * ‖c x‖) μ)
    (hB : Integrable (fun x => ‖b x‖ ^ 2 * ‖c x‖) μ) :
    ‖∫ x, a x * b x * c x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖a x‖ ^ 2 * ‖c x‖ ∂μ) * Real.sqrt (∫ x, ‖b x‖ ^ 2 * ‖c x‖ ∂μ) := by
  let f : α → ℝ := fun x => ‖a x‖ * Real.sqrt ‖c x‖
  let g : α → ℝ := fun x => ‖b x‖ * Real.sqrt ‖c x‖
  have hcm : AEStronglyMeasurable (fun x => Real.sqrt ‖c x‖) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hc.norm
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (ha.norm.mul hcm)).mpr (by
    simpa [f, mul_pow, Real.sq_sqrt] using hA)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq (hb.norm.mul hcm)).mpr (by
    simpa [g, mul_pow, Real.sq_sqrt] using hB)
  have hfg : Integrable (fun x => f x * g x) μ := by
    have h1 : MemLp (f * g) 1 μ := hf.mul hg
    exact memLp_one_iff_integrable.mp h1
  have hnorm : ∀ x, ‖a x * b x * c x‖ = f x * g x := by
    intro x
    dsimp [f, g]
    rw [norm_mul, norm_mul]
    calc
      _ = ‖a x‖ * ‖b x‖ * (Real.sqrt ‖c x‖) ^ 2 := by rw [Real.sq_sqrt (norm_nonneg _)]
      _ = _ := by ring
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (Filter.Eventually.of_forall (fun x => show 0 ≤ f x by dsimp [f]; positivity))
    (Filter.Eventually.of_forall (fun x => show 0 ≤ g x by dsimp [g]; positivity))
    (by simpa using hf) (by simpa using hg)
  have hAeq : (∫ x, (f x) ^ (2 : ℝ) ∂μ) = ∫ x, ‖a x‖ ^ 2 * ‖c x‖ ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp [f, mul_pow, Real.sq_sqrt])
  have hBeq : (∫ x, (g x) ^ (2 : ℝ) ∂μ) = ∫ x, ‖b x‖ ^ 2 * ‖c x‖ ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp [g, mul_pow, Real.sq_sqrt])
  rw [hAeq, hBeq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  exact le_trans (norm_integral_le_of_norm_le hfg
    (Filter.Eventually.of_forall (fun x => (hnorm x).le))) hCS

end CS

end Beta38.Analytic.CO
