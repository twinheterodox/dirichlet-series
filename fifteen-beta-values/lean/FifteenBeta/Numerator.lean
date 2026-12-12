module

public import FifteenBeta.Kernel
public import PoweredBeta.Progression

@[expose] public section

namespace FifteenBeta

open PoweredBeta (pair DivSeries localMap pair_progression map_linear map_pair Integral lin_integral)

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem filler_div (hp : 2 < p) (i : ℕ) :
    DivSeries p 930 (localMap p i (filler p)) := by
  rw [filler, map_prod]
  have he : ∑ k ∈ widths, 2*k = 930 := by
    rw [← mul_sum, widths_sum]; decide
  rw [← he]
  apply DivSeries.prod
  intro k _
  rw [map_prod]
  have h := pair_progression hp i (96*p) k (96*(p:ℤ)) (-2) (Or.inr rfl)
  push_cast at h
  simpa only [neg_mul, sub_eq_add_neg] using h

theorem numerator_div (hp : 2 < p) (i : ℕ) :
    DivSeries p 1650 (localMap p i (numerator p 1)) := by
  have hc : Integral p (localMap p i (Polynomial.X + Polynomial.C ((96*p:ℕ):ℚ))) := by
    simpa only [Int.cast_zero, map_zero, add_zero, map_linear] using
      (show Integral p (localMap p i (Polynomial.X + Polynomial.C ((96*p:ℕ):ℚ) +
        Polynomial.C ((0:ℤ):ℚ))) from by rw [map_linear]; apply lin_integral)
  have hz : DivSeries p 240 (localMap p i
      (∏ j ∈ range (120*p+1), pair (96*p) (2*(j:ℚ)+1))) := by
    rw [prod_range_succ, map_mul, map_prod]
    have h := pair_progression hp i (96*p) 120 1 2 (Or.inl rfl)
    push_cast at h
    have hu : Integral p
        (localMap p i (pair (96*p) (2*((120*p:ℕ):ℚ)+1))) := by
      rw [show 2*((120*p:ℕ):ℚ)+1 = ((2*↑(120*p:ℕ)+1:ℤ):ℚ) by push_cast; rfl, map_pair]
      exact (lin_integral _).mul (lin_integral _)
    simp only [add_comm (1:ℚ)] at h
    exact h.mul (DivSeries.zero hu)
  rw [numerator, map_mul, map_mul, map_pow]
  exact ((DivSeries.zero hc).mul (hz.pow 3)).mul (filler_div hp i)

end
end FifteenBeta
