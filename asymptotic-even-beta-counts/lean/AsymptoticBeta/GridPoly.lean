module

public import AsymptoticBeta.Rising

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Finset BetaCommon

def gridPoly (T : Finset ℚ) (n A : ℕ) : ℚ[X] :=
  C ((A:ℚ)^n / (n.factorial:ℚ)^T.card) * ∏ t ∈ T, rising n t

theorem gridPoly_degree (T : Finset ℚ) (n A : ℕ) :
    (gridPoly T n A).natDegree ≤ n*T.card := by
  unfold gridPoly
  apply (natDegree_mul_le ..).trans
  rw [natDegree_C,zero_add,natDegree_prod_of_monic _ _ (fun t _ ↦ rising_monic n t)]
  simp only [rising_degree,sum_const,smul_eq_mul,mul_comm,le_refl]

theorem gridPoly_integral (Q : Finset ℕ) (n : ℕ) (a : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ)
      (atPoint (a:ℚ) (gridPoly (fractions Q) n (normalizingFactor Q))) := by
  let T := fractions Q
  obtain ⟨z,hz⟩ := payments_dvd n Q
  have hz' : (normalizingFactor Q:ℚ)^n = (∏ t ∈ T, (payment n t.den:ℚ)) * z := by
    exact_mod_cast hz
  have he : gridPoly T n (normalizingFactor Q) = C (z:ℚ) * ∏ t ∈ T, paid n t := by
    simp only [gridPoly,paid,prod_mul_distrib,← map_prod,prod_div_distrib,prod_const]
    rw [← mul_assoc,← map_mul,hz']
    ring_nf
  rw [he,map_mul,atPoint_C,map_prod]
  exact (int_const _ _).mul (IntegralAtScale.prod _ _ fun t _ ↦ paid_integral n t a)

theorem gridPoly_zero {T : Finset ℚ} {t : ℚ} (ht : 1-t ∈ T)
    {n i l : ℕ} (hi : i ≤ n) (hl : l < i) (A : ℕ) :
    (gridPoly T n A).eval (l + t - i) = 0 := by
  simp only [gridPoly,eval_mul,eval_prod]
  apply mul_eq_zero_of_right
  refine prod_eq_zero ht ?_
  simp only [rising,eval_prod,eval_add,eval_X,eval_C]
  refine prod_eq_zero (mem_range.mpr (show i-l-1 < n by omega)) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ i-l),Nat.cast_sub hl.le,Nat.cast_one]
  ring

end AsymptoticBeta
