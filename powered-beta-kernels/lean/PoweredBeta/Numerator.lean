module

public import PoweredBeta.Progression

@[expose] public section

namespace PoweredBeta

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem filler_div (hp : 2 < p) (i : ℕ) :
    DivSeries p 3408 (localMap p i (filler p)) := by
  rw [filler, map_prod]
  have he : ∑ k ∈ widths, 2*(3*k) = 3408 := by
    rw [← mul_sum, ← mul_sum, widths_sum]; decide
  rw [← he]
  apply DivSeries.prod
  intro k _
  rw [map_prod]
  have h := pair_progression hp i (480*p) (3*k) (480*(p:ℤ)) (-2) (Or.inr rfl)
  push_cast at h
  simpa only [neg_mul, sub_eq_add_neg] using h

theorem numerator_div (hp : 2 < p) (i : ℕ) :
    DivSeries p 8208 (localMap p i (numerator p 1)) := by
  have hc : Integral p (localMap p i (Polynomial.X + Polynomial.C ((480*p:ℕ):ℚ))) := by
    simpa only [Int.cast_zero, map_zero, add_zero, map_linear] using
      (show Integral p (localMap p i (Polynomial.X + Polynomial.C ((480*p:ℕ):ℚ) +
        Polynomial.C ((0:ℤ):ℚ))) from by rw [map_linear]; apply lin_integral)
  have hz : DivSeries p 1600 (localMap p i
      (∏ j ∈ range (800*p+1), pair (480*p) (2*(j:ℚ)+1))) := by
    rw [prod_range_succ, map_mul, map_prod]
    have h := pair_progression hp i (480*p) 800 1 2 (Or.inl rfl)
    push_cast at h
    have hu : Integral p
        (localMap p i (pair (480*p) (2*((800*p:ℕ):ℚ)+1))) := by
      rw [show 2*((800*p:ℕ):ℚ)+1 = ((2*↑(800*p:ℕ)+1:ℤ):ℚ) by push_cast; rfl, map_pair]
      exact (lin_integral _).mul (lin_integral _)
    simp only [add_comm (1:ℚ)] at h
    exact h.mul (DivSeries.zero hu)
  rw [numerator, map_mul, map_mul, map_pow]
  exact ((DivSeries.zero hc).mul (hz.pow 3)).mul (filler_div hp i)

end
end PoweredBeta
