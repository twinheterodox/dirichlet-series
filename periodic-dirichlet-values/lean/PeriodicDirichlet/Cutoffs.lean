module

public import PeriodicDirichlet.Density

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset

def classCandidates (D d : ℕ) (G : Finset ℕ) : Finset ℝ :=
  (G.filter fun g ↦ D/g ∣ d).image fun g : ℕ ↦
    (g:ℝ) * ∏ p ∈ g.primeFactors \ d.primeFactors, (1 - (p:ℝ)⁻¹)

def classTerm (D d : ℕ) (G : Finset ℕ) : ℝ :=
  if h : (classCandidates D d G).Nonempty then
    classDensity D d / ((classCandidates D d G).min' h)^2
  else 0

def supportDensity (D : ℕ) (G : Finset ℕ) : ℝ :=
  ∑ d ∈ D.divisors, classTerm D d G

namespace Support

variable {D d g r : ℕ} {G : Finset ℕ}

theorem eligible (hd : 0 < d) (hD : D ≠ 0) (hdr : d*r = D) (hg : g ∣ D) :
    D/g ∣ d ↔ r ∣ g := by
  have hgg := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hD)
  have h1 : D/g ∣ d ↔ D ∣ d*g := by
    rw [← Nat.mul_dvd_mul_iff_right hgg,Nat.div_mul_cancel hg]
  rw [h1,← hdr,Nat.mul_dvd_mul_iff_left hd]

theorem candidate (hd : 0 < d) (hD : D ≠ 0) (hdr : d*r = D) (hg : g ∣ D) (h : r ∣ g) :
    ((g:ℝ) * ∏ p ∈ g.primeFactors \ d.primeFactors, (1 - (p:ℝ)⁻¹)) * d.totient =
    (g/r:ℕ) * (D.totient:ℝ) := by
  have hg' := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hD)
  have hr : r ≠ 0 := by intro e; rw [e,mul_zero] at hdr; exact hD hdr.symm
  have he : g.primeFactors \ d.primeFactors = r.primeFactors \ d.primeFactors := by
    refine Subset.antisymm ?_ (sdiff_subset_sdiff (Nat.primeFactors_mono h hg'.ne') (Subset.refl _))
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have h3 := Nat.primeFactors_mono hg hD h1
    rw [← hdr,Nat.primeFactors_mul hd.ne' hr] at h3
    exact mem_sdiff.mpr ⟨(mem_union.mp h3).resolve_left h2,h2⟩
  have hc : (g:ℝ) = (g/r:ℕ) * (r:ℝ) := by exact_mod_cast (Nat.div_mul_cancel h).symm
  rw [he,totient_eq,totient_eq,← hdr,split_prod hd.ne' hr,Nat.cast_mul,hc]
  ring

theorem min_eq (hG : G ⊆ D.divisors) (hd : 0 < d) (hD : D ≠ 0) (hdr : d*r = D)
    (hc : (classCandidates D d G).Nonempty) :
    (classCandidates D d G).min' hc * d.totient = (supportCut G r:ℝ) * D.totient := by
  obtain ⟨g,hg,he⟩ := mem_image.mp (min'_mem _ hc)
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  have hgd := (Nat.mem_divisors.mp (hG hg)).1
  have hrg := (eligible hd hD hdr hgd).mp hg'
  have hq : (quotients G r).Nonempty :=
    ⟨_,mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hrg⟩,rfl⟩⟩
  rw [supportCut,dite_eq_left hq]
  apply le_antisymm
  · obtain ⟨k,hk,hk'⟩ := mem_image.mp (min'_mem _ hq)
    obtain ⟨hk,hrk⟩ := mem_filter.mp hk
    have hkd := (Nat.mem_divisors.mp (hG hk)).1
    rw [← hk',← candidate hd hD hdr hkd hrk]
    refine mul_le_mul_of_nonneg_right (min'_le _ _ ?_) (Nat.cast_nonneg _)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(eligible hd hD hdr hkd).mpr hrk⟩,rfl⟩
  · rw [← he,candidate hd hD hdr hgd hrg]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast min'_le _ _ (show g/r ∈ quotients G r from
      mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hrg⟩,rfl⟩)

theorem term_eq [NeZero D] (hG : G ⊆ D.divisors) (hd : d ∈ D.divisors) :
    classTerm D d G = limitGain D / (D.totient:ℝ)^2 *
      (d.totient * sieve (primesOf (D/d)) * ((supportCut G (D/d):ℝ)⁻¹)^2) := by
  have hd' := Nat.pos_of_mem_divisors hd
  have hdD := (Nat.mem_divisors.mp hd).1
  have hdr := Nat.mul_div_cancel' hdD
  let : NeZero d := ⟨hd'.ne'⟩
  let : NeZero (D/d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos D) hdD) hd').ne'⟩
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd'
  rw [classTerm]
  split
  next hc =>
    have hl := min_eq hG hd' (NeZero.ne D) hdr hc
    have ha := density_eq d (D/d)
    rw [hdr] at ha
    rw [(eq_div_iff ht.ne').mpr hl,(eq_div_iff ht.ne').mpr ha]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    field_simp
  next hc =>
    have hq : ¬(quotients G (D/d)).Nonempty := by
      rintro ⟨q,hq⟩
      obtain ⟨g,hg,_⟩ := mem_image.mp hq
      obtain ⟨hg,hrg⟩ := mem_filter.mp hg
      have hgD := (Nat.mem_divisors.mp (hG hg)).1
      exact hc ⟨_,mem_image.mpr ⟨g,mem_filter.mpr
        ⟨hg,(eligible hd' (NeZero.ne D) hdr hgD).mpr hrg⟩,rfl⟩⟩
    simp [supportCut,hq]

theorem density_cost [NeZero D] (hG : G ⊆ D.divisors) :
    supportDensity D G = limitGain D / (D.totient:ℝ)^2 * supportCost D G := by
  rw [supportDensity,cost_eq,mul_sum]
  exact sum_congr rfl fun _ hd ↦ term_eq hG hd

theorem coefficient [NeZero D] (hG : G ⊆ D.divisors) (hne : G.Nonempty) :
    2 * K D / Real.sqrt (supportDensity D G) =
      2 * Real.sqrt (K D * D.totient / supportCost D G) := by
  have ht : 0 < (D.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos D)
  have hl : 0 < limitGain D := div_pos kappa_pos (gain_pos _)
  have hc := cost_pos hG hne
  rw [density_cost hG,← gain_K,div_mul_cancel₀ _ ht.ne']
  rw [Real.sqrt_mul (by positivity),Real.sqrt_div hl.le,Real.sqrt_sq ht.le,
      Real.sqrt_div hl.le]
  have hp := Real.sqrt_pos.mpr hl
  have hp' := Real.sqrt_pos.mpr hc
  field_simp
  nlinarith [Real.sq_sqrt hl.le]

end Support
end PeriodicDirichlet
