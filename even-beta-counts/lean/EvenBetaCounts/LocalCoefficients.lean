module

public import EvenBetaCounts.PartialFractions
public import EvenBetaCounts.LocalReduction

@[expose] public section

namespace EvenBetaCounts

open Polynomial

/-- Local Taylor expansion after removing the indicated pole factor.
The remaining denominator has unit constant coefficient. -/
theorem local_coeff_of_partial_fractions {K : Type*} [Field K] {n S : ℕ}
    (x : Fin n → K) (hx : Function.Injective x) (c : Fin n → Fin S → K)
    (P : Polynomial K)
    (hP : P = ∑ i, otherPoleFactors x S i * ∑ j, c i j • (X - C (x i)) ^ (j : ℕ))
    (i : Fin n) :
    ∃ u : Kˣ, PowerSeries.constantCoeff (↑(taylor (x i) (otherPoleFactors x S i)) : PowerSeries K) = ↑u ∧
      ∀ j : Fin S, PowerSeries.coeff (j : ℕ)
        ((↑(taylor (x i) P) : PowerSeries K) *
          (↑(taylor (x i) (otherPoleFactors x S i)) : PowerSeries K).invOfUnit u) = c i j := by
  classical
  let g : Polynomial K →+* PowerSeries K :=
    Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom (x i)).toRingHom
  have hg (p : Polynomial K) : g p = ↑(taylor (x i) p) := rfl
  have hX : g (X - C (x i)) = PowerSeries.X := by rw [hg, taylor_X_sub_C, coe_X]
  let B := g (otherPoleFactors x S i)
  have hB : PowerSeries.constantCoeff B ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show B = g _ from rfl,
      hg, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, taylor_eval, zero_add,
      otherPoleFactors, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1
    simp only [poleFactor, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hx.ne hij.symm))
  let u := (isUnit_iff_ne_zero.mpr hB).unit
  have hu : PowerSeries.constantCoeff B = (u : K) := (IsUnit.unit_spec _).symm
  refine ⟨u, hu, ?_⟩
  let Cn (l : Fin n) := ∑ j : Fin S, c l j • (X - C (x l)) ^ (j : ℕ)
  let F (l : Fin n) := otherPoleFactors x S l * Cn l
  have hd : poleFactor x S i ∣ ∑ l ∈ Finset.univ.erase i, F l := by
    apply Finset.dvd_sum
    intro l hl
    have hne := (Finset.mem_erase.mp hl).1.symm
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
      ⟨hne, Finset.mem_univ _⟩)) _
  obtain ⟨V, hV⟩ := hd
  have hsplit : P = F i + poleFactor x S i * V := by
    change P = ∑ l, F l at hP
    rw [hP, ← Finset.sum_erase_add Finset.univ F (Finset.mem_univ i), hV, add_comm]
  have hpole : g (poleFactor x S i) = PowerSeries.X ^ S := by rw [poleFactor, map_pow, hX]
  have hT : g P * B.invOfUnit u = g (Cn i) + PowerSeries.X ^ S * (g V * B.invOfUnit u) := by
    rw [hsplit, map_add, add_mul, map_mul g (poleFactor x S i), hpole, mul_assoc]
    dsimp only [F]
    rw [map_mul]
    change B * g (Cn i) * B.invOfUnit u + _ = _
    rw [mul_right_comm B, PowerSeries.mul_invOfUnit B u hu, one_mul]
  intro j
  change PowerSeries.coeff (j : ℕ) (g P * B.invOfUnit u) = c i j
  rw [hT, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr j.isLt), add_zero]
  have hcn : taylor (x i) (Cn i) = ∑ k : Fin S, c i k • (X : Polynomial K) ^ (k : ℕ) := by
    change taylorAlgHom (x i) (Cn i) = _
    simp only [Cn, map_sum, map_smul, map_pow, taylorAlgHom_apply, taylor_X_sub_C]
  rw [hg, Polynomial.coeff_coe, hcn]
  change (Polynomial.lcoeff K (j : ℕ)) (∑ k : Fin S, c i k • (X : Polynomial K) ^ (k : ℕ)) = _
  simp only [map_sum, map_smul, lcoeff_apply, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hk
    exact ite_eq_right (fun h ↦ hk (Fin.ext h.symm))

end EvenBetaCounts
