module

public import PoweredBeta.Extra
public import FifteenBeta.Numerator

@[expose] public section

namespace FifteenBeta

open PoweredBeta (Pole Expands local_series denominator_regular localMap cancel_den)

open PowerSeries Finset BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nonselected {q : ℕ} (hq : 0 < q) (hp : 96 < p)
    {c : Pole (96*p) → Fin (31*q) → ℚ} (hc : Expands (numerator p 1 ^ q) c)
    (i : Pole (96*p)) (hi : ¬ p ∣ i.val) (j : Fin (31*q)) :
    localNorm p ((p:ℚ)^(1325*q+j.val) * c i j) < 1 := by
  obtain ⟨F,hF,he⟩ := local_series hc i
  obtain ⟨k,hk,hD⟩ := denominator_regular (by omega) hp i hi (31*q)
  have hx := congrArg (rescale (p:ℚ)) he
  rw [map_mul] at hx
  change rescale _ F * localMap p i.val _ = localMap p i.val _ at hx
  have hh := (numerator_div (by omega : 2 < p) i.val).pow q
  rw [← map_pow, ← hx] at hh
  have ht := cancel_den (t := 1325*q) hD hh (by omega) j.val
  rw [coeff_rescale, hF, ← mul_assoc, ← pow_add] at ht
  exact ht

end
end FifteenBeta
