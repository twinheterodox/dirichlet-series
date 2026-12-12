module

public import AsymptoticBeta.Expansion

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Polynomial Finset AsymptoticBeta BetaCommon
variable {n s a b A : ℕ} {T : Finset ℚ}

theorem pole_top (i : Pole n) (j : Fin s) :
    (otherPoleFactors polePoint s i * (X - C (polePoint i)) ^ j.val).coeff (n*s+(s-1)) =
      if ord j = 1 then 1 else 0 := by
  have hm : (otherPoleFactors polePoint s i).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C _).pow _
  have hd : (otherPoleFactors polePoint s i).natDegree = n*s := by
    rw [otherPoleFactors,natDegree_prod_of_monic]
    · simp [poleFactor,card_erase_of_mem]
    · exact fun k _ ↦ (monic_X_sub_C _).pow _
  let P := otherPoleFactors polePoint s i * (X - C (polePoint i)) ^ j.val
  have hP : P.Monic := hm.mul ((monic_X_sub_C _).pow _)
  have hdeg : P.natDegree = n*s+j.val := by
    unfold P
    rw [hm.natDegree_mul' (pow_ne_zero _ (X_sub_C_ne_zero _)),hd,
      natDegree_pow,natDegree_X_sub_C,mul_one]
  change P.coeff _ = _
  unfold ord
  split
  · rw [show n*s+(s-1) = P.natDegree by omega]
    exact hP
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem harmonic_zero {c : Table n s} (hc : Expands (topPoly T s A n a b) c)
    (hd : n*T.card+a+b < n*s) (j : Fin s) (hj : ord j = 1) :
    ∑ i, c i j = 0 := by
  have hl : (topPoly T s A n a b).natDegree < n*s := by
    unfold topPoly
    apply (natDegree_mul_le ..).trans_lt
    rw [natDegree_C,zero_add]
    apply (natDegree_mul_le ..).trans_lt
    exact (Nat.add_le_add ((natDegree_mul_le ..).trans
      (Nat.add_le_add (gridPoly_degree ..) (basis_degree ..))) (basis_degree ..)).trans_lt hd
  have he := coeff_eq_zero_of_natDegree_lt
    (hl.trans_le (Nat.le_add_right _ (s-1)))
  unfold Expands at hc
  rw [hc,finsetSum_coeff] at he
  refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) he
  rw [mul_sum,finsetSum_coeff,sum_eq_single j]
  · rw [mul_smul_comm,Polynomial.smul_eq_C_mul,coeff_C_mul,pole_top,ite_eq_left hj,mul_one]
  · intro k _ hk
    have hn : ord k ≠ 1 := by unfold ord at *;intro h;exact hk (Fin.ext (by omega))
    rw [mul_smul_comm,Polynomial.smul_eq_C_mul,coeff_C_mul,pole_top,ite_eq_right hn,mul_zero]
  · simp

end PeriodicDirichlet
