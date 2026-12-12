module

public import AsymptoticBeta.Poles

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

theorem Expands.eval {a n : ℕ} {P : Polynomial ℚ} {c : Pole n → Fin a → ℚ}
    (hc : Expands P c) {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : Pole n, t - (polePoint i : K) ≠ 0) :
    P.eval₂ (Rat.castHom K) t / (poleDen a n).eval₂ (Rat.castHom K) t =
      ∑ i, ∑ j, (c i j : K) / (t - (polePoint i : K)) ^ (a - (j : ℕ)) := by
  classical
  let g := eval₂RingHom (Rat.castHom K) t
  let l (i : Pole n) := t - (polePoint i : K)
  let Q := poleDen a n
  have hg (p : Polynomial ℚ) : g p = p.eval₂ (Rat.castHom K) t := rfl
  have hC (a : ℚ) : g (C a) = (a : K) := by rw [hg, eval₂_C]; rfl
  have hX (i : Pole n) : g (X - C (polePoint i)) = l i := by
    rw [map_sub, hC, hg, eval₂_X]
  have hQ : g Q = ∏ i : Pole n, l i ^ a := by
    dsimp only [Q]
    rw [poleDen, map_prod]
    simp only [map_pow, hX]
  have hQne : g Q ≠ 0 := by rw [hQ]; exact prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (ht i))
  change g P / g Q = _
  apply (div_eq_iff hQne).mpr
  change P = _ at hc
  rw [hc, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  have hprod : g (otherPoleFactors polePoint a i) = ∏ k ∈ (univ : Finset (Pole n)).erase i, l k ^ a := by
    simp only [otherPoleFactors, poleFactor, map_prod, map_pow, hX]
  have he : g Q = g (otherPoleFactors polePoint a i) * l i ^ a := by
    rw [hQ,hprod,prod_erase_mul _ _ (mem_univ i)]
  rw [smul_eq_C_mul, map_mul, hC, map_pow, hX, he]
  have hlj : l i ^ a = l i ^ (a-(j : ℕ)) * l i ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  rw [hlj]
  field_simp [ht i]
  ring

end AsymptoticBeta
