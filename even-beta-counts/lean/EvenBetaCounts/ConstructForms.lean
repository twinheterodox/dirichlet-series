module

public import EvenBetaCounts.CoefficientIntegrality
public import EvenBetaCounts.CriterionReduction

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset Filter
open scoped Topology

/-- The coefficient arrays exist for each index and are uniquely determined. -/
theorem exists_pole_family {B r s E : ℕ} (hB : 0 < B)
    (hdeg : (2*r+4)*totientSum B ≤ s+1) (hE : E < s)
    (W : ℕ → Polynomial ℤ) (hw : ∀ n, (W n).natDegree ≤ E) :
    ∃ A : (n : ℕ) → Pole n → Fin (s+1) → ℚ, ∀ n,
      IsPoleExpansion B r (s+1) n ((W n).map (Int.castRingHom ℚ)) (A n) := by
  classical
  exact (Classical.skolem.mp fun n ↦ exists_poleExpansion hB hdeg
    (show E+1 < s+1 by omega) _ (natDegree_map_le.trans (hw n)))

/-- Multiplying by the remaining powers of the LCM and summing clears rho. -/
theorem rowRho_integral {B r s n : ℕ} (hB : 0 < B) (W : Polynomial ℤ)
    {A : Pole n → Fin (s+1) → ℚ}
    (hA : IsPoleExpansion B r (s+1) n (W.map (Int.castRingHom ℚ)) A)
    {i : ℕ} (hi : i ∈ betaIndices s) :
    ∃ z : ℤ, (z : ℚ) = (4 * Nat.lcmUpto n : ℚ) ^ (s+1) * ∑ h, poleCoeff A (2*i) h := by
  have hib : 1 ≤ i ∧ i ≤ s/2 := mem_Icc.mp hi
  have hj : s+1-2*i < s+1 := by omega
  let j : Fin (s+1) := ⟨s+1-2*i, hj⟩
  have horder : s+1-j.val = 2*i := by dsimp [j]; omega
  let d : ℕ := 4 * Nat.lcmUpto n
  have hd : (d : ℚ) = 4 * (Nat.lcmUpto n : ℚ) := by simp [d]
  rw [← hd]
  apply integral_mul_sum
  intro h _
  obtain ⟨z, hz⟩ := poleExpansion_coeff_integral hB W hA h j
  refine ⟨(d : ℤ)^(2*i)*z, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hz, ← hd,
    ← mul_assoc, ← pow_add, ← horder, poleCoeff_at_order]
  congr 2
  omega

/-- Assemble the arithmetic and analytic estimates with a seed and the
prime-dilation congruences for the same coefficient array. -/
theorem countForms_of_rows {k r s E P tau D : ℕ} (hD : D ≠ 0) {u C : ℝ}
    (hr : 0 < r) (hdeg : (2*r+4)*totientSum (k+1) < s+1) (hE : E+3 ≤ s+1)
    (hu : 0 < u) (hC : 0 < C)
    (hf : saddleTest (k+1) r (s+1) u < 1) (hU : rateTest (k+1) r (s+1) u < 1)
    (W : ℕ → Polynomial ℤ)
    (hwodd : ∀ (n : ℕ) (t : ℚ), (W n).eval₂ (Int.castRingHom ℚ) (-4*(n:ℚ)-t) =
        -(W n).eval₂ (Int.castRingHom ℚ) t)
    (hW : ∀ (n : ℕ) (y : ℝ), 1 ≤ y → (n:ℝ) ≤ y → |(W n).eval₂ (Int.castRingHom ℝ) y| ≤ C*y^E)
    (A : (n : ℕ) → Pole n → Fin (s+1) → ℚ)
    (hA : ∀ n, IsPoleExpansion (k+1) r (s+1) n ((W n).map (Int.castRingHom ℚ)) (A n))
    (hs₀ : ∀ b : Fin k, rowConstant (b.val+1) (A 1) = 0)
    (hs₁ : rowConstant (k+1) (A 1) ≠ 0)
    (hpq : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p ≡ 1 [MOD D] → ∃ v : ℚ_[p], ‖v‖ = 1 ∧ ∀ b : Fin (k+1),
      ‖(p : ℚ_[p])^tau * (rowConstant (b.val+1) (A p) : ℚ_[p]) -
        v * (rowConstant (b.val+1) (A 1) : ℚ_[p])‖ < 1)
    (hpr : ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p ≡ 1 [MOD D] → ∀ i ∈ betaIndices s,
      ‖(p : ℚ_[p])^tau * ((∑ h, poleCoeff (A p) (2*i) h : ℚ) : ℚ_[p])‖ < 1) :
    Nonempty (CountForms s k) := by
  let q (n : ℕ) (b : Fin (k+1)) := rowConstant (b.val+1) (A n)
  let rho (n i : ℕ) := ∑ h, poleCoeff (A n) (2*i) h
  let Z (n : ℕ) := 4 * Nat.lcmUpto n
  let V (n : ℕ) := (W n).map (Int.castRingHom ℚ)
  have hd (n : ℕ) : 0 < Z n := Nat.mul_pos (by decide) (Nat.lcmUpto_pos n)
  have hb (b : Fin (k+1)) : b.val+1 ≤ k+1 := b.isLt
  refine ⟨{ q := q, rho := rho, δ := fun n ↦ (Z n)^(s+1), tau := tau, cutoff := P
            modulus := D, modulus_ne := hD
            δ_pos := fun n _ ↦ pow_pos (hd n) _
            q_integral := ?_, rho_integral := ?_
            seed_zero := hs₀, seed_ne := hs₁, small := ?_, prime_q := hpq, prime_rho := hpr }⟩
  · intro n _ b
    simpa only [Z, q, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      rowConstant_integral (Nat.succ_pos b.val) (hb b) (hA n)
        (poleExpansion_coeff_integral (Nat.succ_pos k) (W n) (hA n))
  · intro n _ i hi
    simpa only [Z, rho, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      rowRho_integral (Nat.succ_pos k) (W n) (hA n) hi
  · intro b
    have hmap : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
      ext z
      exact Rat.cast_intCast z
    have hB := Nat.succ_pos k
    have hdec := tendsto_cleared_gridForm hB hr (Nat.succ_pos b.val) (hb b) hdeg hE hu hC hf hU
      (fun n y ↦ (V n).eval₂ (Rat.castHom ℝ) y) (fun n y hy hy' ↦ by
        simpa only [V, eval₂_map, hmap] using hW n y hy hy')
    apply hdec.congr'
    have ho : ∀ᶠ n in oddAtTop, Odd n :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hn ↦ hn)
    filter_upwards [ho] with n hn
    have hwQ (t : ℚ) : (V n).eval (-4*(n:ℚ)-t) = -(V n).eval t := by
      simp only [V, eval_map]
      exact hwodd n t
    change ((Z n : ℕ) : ℝ)^(s+1) * gridForm (k+1) r (s+1) (b.val+1)
      (fun m y ↦ (V m).eval₂ (Rat.castHom ℝ) y) n = _
    rw [gridForm_eq_row hB hn (Nat.succ_pos b.val) hwQ (hA n)]
    simp only [Nat.cast_pow, q, rho]

end EvenBetaCounts
