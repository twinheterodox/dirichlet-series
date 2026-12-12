module

public import PeriodicDirichlet.Bridge

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Matrix Real
variable {D δ s k m : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ}

theorem side_integral (H : Family Q U f) (W : Coeffs Q f δ s) (he : Even s)
    (hδ : δ ≤ 1) (hn : ¬Matches f δ)
    (hk : 0 < k) (hd : 2*k*(fractions U).card+2*m+1 ≤ 2*k*s) :
    whole (sideMinor (sides U W) s (normalizingFactor U) k m) := by
  have hp := H.pos
  have hr := H.reflect
  obtain ⟨t,_⟩ := leading_discrepancy H W hn
  let T := fractions U
  let w := sideMasses (sides U W) s (normalizingFactor U) k
  let d := T.min' ⟨_,t.property⟩
  have hb : (0:ℝ) < d := by exact_mod_cast (hp d (T.min'_mem _)).1
  have hb' (u : ↥T) : (d:ℝ) ≤ u.val := by unfold d; exact_mod_cast T.min'_le _ u.property
  have hsum : Moments w atom (m+m) :=
    side_moments hp hr he hk _ hb hb' (by omega)
  have hdet := gram_det (realBasis_monic k (2*k)) (realBasis_degree k (2*k)) hsum
  unfold sideMinor
  rw [rescale_det,← hdet,← rescale_det]
  apply whole_det
  intro i j
  obtain ⟨c,hc,hi⟩ := expansion_exists U (show 0 < 2*k by omega)
    (show 2*k*(fractions U).card+i.val+j.val < 2*k*s by omega)
  have hs : Summable (gridTerm U W k i.val j.val) :=
    (gram_term (realBasis_degree k (2*k)) hsum i j).summable.div_const _
  have hh (r : Fin s) (hr' : ord r = 1) : ∑ l, symPair δ c l r = 0 := by
    rw [pair_sum,harmonic_zero hc (by omega) r hr',mul_zero]
  have hint := eliminate H W (symPair_integral δ hi)
    (symPair_zero δ (expansion_zero hc hp hr) hr) (pair_vanish δ hδ c) hh
  rw [← PeriodicDirichlet.sum_term H W hc hs hh] at hint
  unfold gridTerm at hint
  rw [tsum_div_const,← mul_div_assoc] at hint
  exact hint

theorem grid_lower (F : Family Q U f) (hδ : δ ≤ 1) (hn : ¬Matches f δ)
    (he : Even s) {H C : ℝ}
    (hb : 64 * (1 + ∑ q ∈ U, (q.totient:ℝ)) ≤ H)
    (hc : H < C) (hs : H + 2*C + 100 < s)
    (hr : log (normalizingFactor U) + 100*s + (s - H - 2*C)*log (H/C) < 0) :
    Q.card ≤ count f δ s + 1 := by
  by_contra! hbad
  obtain ⟨W⟩ := coeffs_exist F.positive hbad
  obtain ⟨t,ht⟩ := leading_discrepancy F W hn
  have ha : 0 < normalizingFactor U := prod_pos fun q hq ↦
    charge_pos (lt_trans Nat.zero_lt_one (F.large q hq))
  have hb' : 64*(1+((fractions U).card:ℝ)) ≤ H := by
    rw [fractions_card,Nat.cast_sum]
    exact hb
  obtain ⟨k,m,hk,_,hd,hne,hlt⟩ := sideMinor_small F.pos F.reflect he ha hb' hc hs hr (sides U W) t ht
  obtain ⟨z,hz⟩ := side_integral F W he hδ hn hk hd
  rw [← hz,← Int.cast_abs] at hlt
  have hu : |z| < 1 := by exact_mod_cast hlt
  have := abs_lt.mp hu
  exact hne (by rw [← hz,show z = 0 by omega,Int.cast_zero])

end PeriodicDirichlet
