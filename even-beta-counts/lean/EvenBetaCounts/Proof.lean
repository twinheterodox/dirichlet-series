module

public import EvenBetaCounts.GramRows
public import EvenBetaCounts.DilationRows
public import EvenBetaCounts.ConstructForms

@[expose] public section

namespace EvenBetaCounts

open Complex Filter MeasureTheory Finset Polynomial
open scoped Topology

noncomputable section

/-- The seed and the dilation estimates apply to the same homogeneous multiplier.
It suffices to take the unbounded progression of primes congruent to one modulo
four times the factorial of the row count. -/
theorem formsConstruction : FormsConstruction := by
  intro B s r u hB _ hr hu hdeg hf hU
  cases B with
  | zero => omega
  | succ k =>
    let J := (kernelDistances (k+1)).card-1
    let E := 2*J+1
    let D := 4*(k+1).factorial
    have hD : D ≠ 0 := by unfold D; positivity
    have hE : E+3 ≤ s+1 := kernelMultiplier_degree_margin hB hr hdeg
    obtain ⟨z, hz⟩ := exists_homogeneous_seed (k := k) hr hdeg
    let W := homogeneousMultiplier J z
    obtain ⟨C, hC, hW⟩ := homogeneousMultiplier_growth J z
    obtain ⟨A, hA⟩ := exists_pole_family hB hdeg.le (show E < s by omega) W
      (homogeneousMultiplier_natDegree J z)
    obtain ⟨hs₀, hs₁⟩ := hz _ (hA 1)
    let P := 4*(k+1)+1
    have data (p : ℕ) [Fact p.Prime] (hp : P ≤ p) (hm : p ≡ 1 [MOD D]) :
        ∃ v, DilationData p (s+1) E (A p) (A 1) v := by
      unfold P at hp
      exact dilation_data hB (by omega) (by omega) hm z (show E+1 < s+1 by omega) (hA p) (hA 1)
    refine countForms_of_rows (P := P) (tau := s+1-(E+1)) hD (by omega) hdeg hE hu hC hf hU W
      (homogeneousMultiplier_reflect J z) hW A hA hs₀ hs₁ ?_ ?_
    · intro p _ hp hm
      obtain ⟨v, hv⟩ := data p hp hm
      refine ⟨(v : ℚ_[p]), hv.unit, ?_⟩
      intro b
      unfold P at hp
      have hm' : p ≡ 1 [MOD 4] := hm.of_dvd (dvd_mul_right _ _)
      have hh := hv.row (by omega) (b := b.val+1) (by omega) (by omega) hm'
      simpa only [localNorm, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hh
    · intro p _ hp hm i _
      obtain ⟨v, hv⟩ := data p hp hm
      simpa only [localNorm, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using
        hv.rho (by omega) (2*i)

end

end EvenBetaCounts
