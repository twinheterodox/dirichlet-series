module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalRatMat.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalOutline

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

theorem kap_C_mul (n : ℕ) (a : ℚ) (P : ℚ[X]) (c : ℤ) (l : ℕ) :
    kap n (C a * P) c l = a * kap n P c l := by
  simp only [kap, ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem Lam_C_mul (n : ℕ) (z : Fin 17 → ℚ) (a : ℚ) (P : ℚ[X]) :
    Lam n z (C a * P) = a * Lam n z P := by
  simp only [Lam, kap_C_mul, mul_sum]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro l _; ring

theorem rPart_apply (n : ℕ) (P : ℚ[X]) :
    rPart n P = -∑ c ∈ win n, ∑ l ∈ Icc 1 34, ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) *
      ((l + 3).choose 4 : ℚ) * partialBeta ((bN n : ℤ) - c).toNat (l + 4)) * kap n P c l := by
  simp [rPart, LinearMap.sum_apply, LinearMap.smul_apply]

theorem cPart_apply (n j : ℕ) (P : ℚ[X]) :
    cPart n j P = ∑ c ∈ win n, ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (2 * j) * ((2 * j - 1).choose 4 : ℚ)) *
      kap n P c (2 * j - 4) := by
  simp [cPart, LinearMap.sum_apply, LinearMap.smul_apply]

theorem gam_eq_sum (z : Fin 17 → ℚ) (l : ℕ) :
    gam z l = ∑ k : Fin 17, if l = 2 * k.val + 2 then z k else 0 := by
  unfold gam
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l / 2 - 1, by omega⟩]
    · rw [ite_eq_left (by simp; omega)]
    · intro k _ hk
      rw [ite_eq_right]
      intro hl; apply hk; ext; simp; omega
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right]
    intro hl; apply h; have := k.isLt; omega

theorem sum_gam (z : Fin 17 → ℚ) (g : ℕ → ℚ) :
    ∑ l ∈ Icc 1 34, g l * gam z l = ∑ k : Fin 17, z k * g (2 * k.val + 2) := by
  simp only [gam_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Icc 1 34) (2 * k.val + 2), ite_eq_left (by simp; have := k.isLt; omega)]
  ring

theorem rc_eq_Lam (n : ℕ) (z : Fin 17 → ℚ) (P : ℚ[X]) :
    rPart n P + ∑ k : Fin 17, z k * cPart n (k.val + 3) P = Lam n z P := by
  have hc : ∀ k : Fin 17, cPart n (k.val + 3) P = ∑ c ∈ win n,
      ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ ((2 * k.val + 2) + 4) * (((2 * k.val + 2) + 3).choose 4 : ℚ)) *
        kap n P c (2 * k.val + 2) := by
    intro k
    rw [cPart_apply]
    apply sum_congr rfl; intro c _
    rw [show 2 * (k.val + 3) = (2 * k.val + 2) + 4 by ring, show (2 * k.val + 2) + 4 - 1 = (2 * k.val + 2) + 3 by omega,
      show (2 * k.val + 2) + 4 - 4 = 2 * k.val + 2 by omega]
  simp only [hc, rPart_apply, Lam, W0, mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Fin 17)))]
  rw [← sub_eq_neg_add, ← sum_sub_distrib]
  apply sum_congr rfl; intro c _
  have hg := sum_gam z (fun l => (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℚ) * kap n P c l)
  simp only [mul_sub, sum_sub_distrib]
  rw [show (∑ l ∈ Icc 1 34, ((l + 3).choose 4 : ℚ) * kap n P c l * ((-1) ^ (c.natAbs + 1) * 2 ^ (l + 4) * gam z l))
      = ∑ l ∈ Icc 1 34, ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℚ) * kap n P c l) * gam z l
      from sum_congr rfl (fun l _ => by ring), hg]
  congr 1
  apply sum_congr rfl; intro l _; ring

theorem basisE_eq (i : ℕ) : basisE (K := ℚ) i = C (1 / ((2 * i).factorial : ℚ)) * Bp i := by
  simp [basisE, Bp]

theorem ratMat_entry : RatMatProp := by
  intro n z i j
  have hP : basisE (K := ℚ) i * basisE j =
      C (1 / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ))) * (Bp i * Bp j) := by
    rw [basisE_eq, basisE_eq]
    rw [show (1 / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ))) =
      (1 / ((2 * i).factorial : ℚ)) * (1 / ((2 * j).factorial : ℚ)) by ring, map_mul]
    ring
  rw [rc_eq_Lam, hP, Lam_C_mul]
  ring

end Beta38.Arith.LO
