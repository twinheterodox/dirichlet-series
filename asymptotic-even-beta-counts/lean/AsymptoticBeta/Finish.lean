module

public import AsymptoticBeta.Bridge

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Matrix
variable {s k m : ℕ} {Q : Finset ℕ}

theorem whole_det (M : Matrix (Fin m) (Fin m) ℝ) (h : ∀ i j, whole (M i j)) :
    whole M.det := by
  unfold whole at h
  choose z hz using h
  let N : Matrix (Fin m) (Fin m) ℤ := Matrix.of z
  have he : (Int.castRingHom ℝ).mapMatrix N = M := Matrix.ext fun i j ↦ hz i j
  refine ⟨N.det,?_⟩
  change (Int.castRingHom ℝ) N.det = _
  rw [RingHom.map_det,he]

theorem minor_whole (hQ : good Q) (hcl : ClosedGrid Q) (W : Weights Q s) (he : Even s)
    (hk : 0 < k) (hd : 2*k*(fractions Q).card+2*m+1 ≤ 2*k*s) :
    whole (minor (massesAt W) s (normalizingFactor Q) k m) := by
  have hp := fractions_pos hQ
  have hr := fractions_reflect hQ
  obtain ⟨t,_⟩ := leading hQ hcl W
  let T := fractions Q
  let w := masses (massesAt W) s (normalizingFactor Q) k
  let d := T.min' ⟨_,t.property⟩
  have hb : (0:ℝ) < d := by exact_mod_cast (hp d (T.min'_mem _)).1
  have hb' (u : ↥T) : (d:ℝ) ≤ u.val := by unfold d; exact_mod_cast T.min'_le _ u.property
  have hsum : Moments w atom (m+m) :=
    kernel_moments hp hr he hk _ hb hb' (by omega)
  have hdet := gram_det (realBasis_monic k (2*k)) (realBasis_degree k (2*k)) hsum
  unfold minor
  rw [rescale_det,← hdet,← rescale_det]
  apply whole_det
  intro i j
  obtain ⟨c,hc,hi⟩ := expansion_exists Q (show 0 < 2*k by omega)
    (show 2*k*(fractions Q).card+i.val+j.val < 2*k*s by omega)
  have hs : Summable (term W k i.val j.val) :=
    (gram_term (realBasis_degree k (2*k)) hsum i j).summable.div_const _
  have hint := form_whole hQ hcl W (paired_integral hi)
    (paired_zero (expansion_zero hc hp hr) hr) (paired_odd c)
  rw [← sum_term hQ hcl W hc hs] at hint
  unfold term at hint
  rw [tsum_div_const,← mul_div_assoc] at hint
  exact hint

theorem finite_grids (s : ℕ) (Q : Finset ℕ) (H C : ℝ) (h : Admissible s Q H C) :
    Q.card ≤ irrationalCount s := by
  by_contra! hbad
  obtain ⟨W⟩ := weights_exist h.denominator hbad
  obtain ⟨t,ht⟩ := leading h.denominator h.closed W
  have ha : 0 < normalizingFactor Q := prod_pos fun q hq ↦ charge_pos (h.denominator q hq).1
  have hb : 64*(1+((fractions Q).card:ℝ)) ≤ H := by
    rw [fractions_card,Nat.cast_sum]
    exact h.budget
  obtain ⟨k,m,hk,_,hd,hne,hlt⟩ := minor_small (fractions_pos h.denominator)
    (fractions_reflect h.denominator) h.even ha hb h.large h.space h.rate_lt (massesAt W) t ht
  obtain ⟨z,hz⟩ := minor_whole h.denominator h.closed W h.even hk hd
  rw [← hz,← Int.cast_abs] at hlt
  have hu : |z| < 1 := by exact_mod_cast hlt
  have := abs_lt.mp hu
  exact hne (by rw [← hz,show z = 0 by omega,Int.cast_zero])

/-- Theorem 1.1 for sufficiently large even cutoffs. -/
theorem irrational_count (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Even s →
      (2 * Real.sqrt (kappa / 3) - ε) * scale s ≤ (irrationalCount s : ℝ) :=
  of_finite_grids finite_grids ε hε

end AsymptoticBeta
