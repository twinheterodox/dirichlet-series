module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalOutline.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

def RatMatProp : Prop :=
  ∀ (n : ℕ) (z : Fin 17 → ℚ) (i j : ℕ),
    rPart n (basisE i * basisE j) + ∑ k : Fin 17, z k * cPart n (k.val + 3) (basisE i * basisE j) =
      Lam n z (Bp i * Bp j) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ))

def ClassSumProp : Prop :=
  ∀ (n p : ℕ) (z : Fin 17 → ℚ), 1 ≤ n → p.Prime → p ≠ 2 → ∀ P : ℚ[X], P.natDegree ≤ 2 * Nn n →
    Lam n z P = ∑ ρ ∈ range ((p - 1) / 2 + 1), PhiL p n z ρ P

def ClassMinorProp : Prop :=
  ∀ (n p : ℕ) (z : Fin 17 → ℚ), 1 ≤ n → p.Prime → p ≠ 2 → 10000 * n < p ^ 2 → ¬ p ∣ denZ z →
    ∀ ρ ∈ Icc 1 ((p - 1) / 2), ∀ (T : ℤ) (m : ℕ) (F G : Fin m → ℕ), (∀ i, F i < Nn n) → (∀ j, G j < Nn n) →
      PadicLower p (T * m - Hdual p n ρ T)
        (polynomialGram (PhiL p n z ρ) (fun i => Bp (F i)) (fun j => Bp (G j))).det

def Class0MinorProp : Prop :=
  ∀ (n p : ℕ) (z : Fin 17 → ℚ), 1 ≤ n → p.Prime → p ≠ 2 → 10000 * n < p ^ 2 → ¬ p ∣ denZ z →
    ∀ (T : ℤ) (m : ℕ) (F G : Fin m → ℕ), (∀ i, F i < Nn n) → (∀ j, G j < Nn n) →
      PadicLower p (T * m - H0 p n T)
        (polynomialGram (PhiL p n z 0) (fun i => Bp (F i)) (fun j => Bp (G j))).det

def H0BoundProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℤ → ℝ, ∀ (n p : ℕ), 1 ≤ n → p.Prime → ε * (1000 * (n : ℝ)) < p →
    ∀ T : ℤ, (H0 p n T : ℝ) ≤ C₀ T

def SmallEntryProp : Prop :=
  ∀ (z : Fin 17 → ℚ) (n : ℕ), 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ i j : Fin (Nn n),
    PadicLower p (-(38 * (Nat.log p (10000 * n) : ℤ) + multiplicity p (denZ z))) (ratMat n z i j)

theorem smallPrime_of (hS : SmallEntryProp) : SmallPrimeProp := by
  intro z n hn p hp hp2 rows cols hdet
  have := Fact.mk hp
  have h := padicLower_det_uniform ((ratMat n z).submatrix rows cols)
    (-(38 * (Nat.log p (10000 * n) : ℤ) + multiplicity p (denZ z))) (fun i j => hS z n hn p hp hp2 _ _)
  have h' := h.of_ne_zero hdet
  simp only [Fintype.card_fin] at h'
  linarith

theorem sum_Icc_one_eq_range_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ ρ ∈ range (k + 1), f ρ = f 0 + ∑ ρ ∈ Icc 1 k, f ρ := by
  rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  congr 1

theorem pen_sum (k : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    ∑ ρ : Fin (k + 1), (if ρ.val = 0 then a else f ρ.val) = a + ∑ ρ ∈ Icc 1 k, f ρ := by
  rw [Fin.sum_univ_eq_sum_range (fun ρ => if ρ = 0 then a else f ρ) (k + 1), sum_Icc_one_eq_range_succ,
    ite_eq_left rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp only [mem_Icc] at hρ
  rw [ite_eq_right (by omega)]

set_option maxHeartbeats 1000000 in
theorem localBound_of (hR : RatMatProp) (hC : ClassSumProp) (hM : ClassMinorProp) (hM0 : Class0MinorProp)
    (hH : H0BoundProp) : LocalProp := by
  intro z ε hε
  obtain ⟨C₀, hC₀⟩ := hH ε hε
  refine ⟨C₀, Nat.ceil (10 / (1000 * ε ^ 2)) + Nat.ceil ((denZ z : ℝ) / (1000 * ε)) + 1, ?_⟩
  intro n hN p hp hp2 hpε T rows cols hdet
  have := Fact.mk hp
  have hn1 : 1 ≤ n := by omega
  have hnR : (10 / (1000 * ε ^ 2) : ℝ) + 1 ≤ n := by
    have h1 := Nat.le_ceil (10 / (1000 * ε ^ 2))
    have h2 : ((Nat.ceil (10 / (1000 * ε ^ 2)) + Nat.ceil ((denZ z : ℝ) / (1000 * ε)) + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hN
    push_cast at h2
    have := Nat.cast_nonneg (α := ℝ) (Nat.ceil ((denZ z : ℝ) / (1000 * ε)))
    linarith
  have hnD : (denZ z : ℝ) / (1000 * ε) ≤ n := by
    have h1 := Nat.le_ceil ((denZ z : ℝ) / (1000 * ε))
    have h2 : ((Nat.ceil (10 / (1000 * ε ^ 2)) + Nat.ceil ((denZ z : ℝ) / (1000 * ε)) + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hN
    push_cast at h2
    have := Nat.cast_nonneg (α := ℝ) (Nat.ceil (10 / (1000 * ε ^ 2)))
    linarith
  -- p² > 10000 n and p ∤ D
  have hpos : (0 : ℝ) < ε * (1000 * (n : ℝ)) := by positivity
  have hsq : 10000 * n < p ^ 2 := by
    have h6 : (10000 : ℝ) * n < (p : ℝ) ^ 2 := by
      have hA : (10 / (1000 * ε ^ 2) : ℝ) < n := by linarith
      have hB : (10000 : ℝ) * n < (ε * (1000 * n)) ^ 2 := by
        have : (10 : ℝ) < 1000 * ε ^ 2 * n := by
          rw [div_lt_iff₀ (by positivity)] at hA; linarith
        nlinarith
      nlinarith
    exact_mod_cast h6
  have hpD : ¬ p ∣ denZ z := by
    intro hd
    have hD0 : 0 < denZ z := Finset.prod_pos (fun k _ => (z k).den_pos)
    have hle := Nat.le_of_dvd hD0 hd
    have : (denZ z : ℝ) ≤ ε * (1000 * n) := by
      rw [div_le_iff₀ (by positivity)] at hnD; linarith
    have : (p : ℝ) ≤ denZ z := by exact_mod_cast hle
    linarith
  -- the B-basis matrix as a sum of class matrices
  let FR : Fin (Kn n) → ℕ := fun k => (rows k).val
  let FC : Fin (Kn n) → ℕ := fun k => (cols k).val
  let A : Fin ((p - 1) / 2 + 1) → Matrix (Fin (Kn n)) (Fin (Kn n)) ℚ := fun ρ =>
    polynomialGram (PhiL p n z ρ.val) (fun i => Bp (FR i)) (fun j => Bp (FC j))
  let pen : Fin ((p - 1) / 2 + 1) → ℤ := fun ρ => if ρ.val = 0 then H0 p n T else Hdual p n ρ.val T
  have hloc : ∀ a, MinorLower (p := p) (A a) (fun m => T * m - pen a) := by
    intro a m r c
    have he : (A a).submatrix r c =
        polynomialGram (PhiL p n z a.val) (fun i => Bp (FR (r i))) (fun j => Bp (FC (c j))) := rfl
    rw [he]
    by_cases ha : a.val = 0
    · have h := hM0 n p z hn1 hp hp2 hsq hpD T m (fun i => FR (r i)) (fun j => FC (c j))
        (fun i => (rows (r i)).isLt) (fun j => (cols (c j)).isLt)
      simp only [pen, ha, ite_true]
      exact h
    · have hρ : a.val ∈ Icc 1 ((p - 1) / 2) := by
        have := a.isLt; simp only [mem_Icc]; omega
      have h := hM n p z hn1 hp hp2 hsq hpD a.val hρ T m (fun i => FR (r i)) (fun j => FC (c j))
        (fun i => (rows (r i)).isLt) (fun j => (cols (c j)).isLt)
      simp only [pen, ha, ite_false]
      exact h
  have hsum := sum_matrix_dual_lower (p := p) A T pen hloc
  -- the class matrices sum to the B-basis Gram matrix of `Λ`
  have hGram : ∀ i j, (∑ a, A a) i j = Lam n z (Bp (FR i) * Bp (FC j)) := by
    intro i j
    rw [Matrix.sum_apply]
    have hdeg : (Bp (FR i) * Bp (FC j)).natDegree ≤ 2 * Nn n := by
      have hB : ∀ k, (Bp k).natDegree ≤ k := by
        intro k
        unfold Bp
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine (Finset.sum_le_sum (fun a _ => Polynomial.natDegree_X_sub_C_le _)).trans ?_
        simp
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 := hB (FR i); have h2 := hB (FC j)
      have h3 : FR i < Nn n := (rows i).isLt
      have h4 : FC j < Nn n := (cols j).isLt
      omega
    rw [hC n p z hn1 hp hp2 _ hdeg, ← Fin.sum_univ_eq_sum_range]
    rfl
  -- the factorial scaling
  have hsub : (ratMat n z).submatrix rows cols =
      Matrix.diagonal (fun k => ((2 * FR k).factorial : ℚ)⁻¹) * (∑ a, A a) *
        Matrix.diagonal (fun k => ((2 * FC k).factorial : ℚ)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hGram]
    simp only [Matrix.submatrix_apply, ratMat]
    rw [hR n z (rows i).val (cols j).val]
    simp only [FR, FC]
    field_simp
  have hdetEq : ((ratMat n z).submatrix rows cols).det =
      (∏ k, ((2 * FR k).factorial : ℚ)⁻¹) * (∑ a, A a).det * ∏ k, ((2 * FC k).factorial : ℚ)⁻¹ := by
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hfact : ∀ (F : Fin (Kn n) → ℕ), PadicLower p (∑ k, -(multiplicity p (2 * F k).factorial : ℤ))
      (∏ k, ((2 * F k).factorial : ℚ)⁻¹) := by
    intro F
    apply padicLower_prod
    intro k _
    apply PadicLower.inv
    rw [padicValRat.of_nat]
  have htot : PadicLower p ((∑ k, -(multiplicity p (2 * FR k).factorial : ℤ)) +
      (T * (Kn n : ℤ) - ∑ a, pen a) + ∑ k, -(multiplicity p (2 * FC k).factorial : ℤ))
      ((ratMat n z).submatrix rows cols).det := by
    rw [hdetEq]
    exact ((hfact FR).mul hsum).mul (hfact FC)
  have hv := htot.of_ne_zero hdet
  have hpen : ∑ a : Fin ((p - 1) / 2 + 1), pen a = H0 p n T + ∑ ρ ∈ Icc 1 ((p - 1) / 2), Hdual p n ρ T := by
    show ∑ a : Fin ((p - 1) / 2 + 1), (if a.val = 0 then H0 p n T else Hdual p n a.val T) = _
    exact pen_sum ((p - 1) / 2) (H0 p n T) (fun ρ => Hdual p n ρ T)
  rw [hpen] at hv
  have hH0 := hC₀ n p hn1 hp hpε T
  have hfc : ((factCharge p n rows cols : ℕ) : ℤ) =
      (∑ k, (multiplicity p (2 * FR k).factorial : ℤ)) + ∑ k, (multiplicity p (2 * FC k).factorial : ℤ) := by
    simp [factCharge, FR, FC]
  simp only [Finset.sum_neg_distrib] at hv
  have hv' : (T * (Kn n : ℤ) - (H0 p n T + ∑ ρ ∈ Icc 1 ((p - 1) / 2), Hdual p n ρ T)) -
      (factCharge p n rows cols : ℤ) ≤ padicValRat p ((ratMat n z).submatrix rows cols).det := by
    rw [hfc]; linarith
  have hvR : ((T * (Kn n : ℤ) - (H0 p n T + ∑ ρ ∈ Icc 1 ((p - 1) / 2), Hdual p n ρ T)) -
      (factCharge p n rows cols : ℤ) : ℤ) ≤ (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) := by
    exact_mod_cast hv'
  push_cast at hvR
  linarith

end Beta38.Arith.LO
