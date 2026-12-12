module

/- Adapted for an interval upper bound from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import BetaIrrational.I3.Glue.Sharp
public import PoweredBeta.Bound.Partition
public import PoweredBeta.Bound.Tail

@[expose] public section

namespace BetaIrr.I3
open Filter Topology Finset

def intervalCost : ℚ := 1589/100

def IntegralBound : Prop := Bound.Chunk ⟨1, 1⟩ ⟨320, 1⟩ 1081434470403

theorem sharp_bound (hc : IntegralBound) :
    ∃ εS : ℕ → ℝ, Tendsto εS atTop (𝓝 0) ∧
    ∀ᶠ m in atTop,
      ∑ p ∈ (Arith.primesD m).filter (fun p => p ≤ nOf m ∧ Arith.NN m < p ^ 2),
          ((Arith.Esharp m p : ℝ) - (G : ℝ) * ((nOf m / p : ℕ) : ℝ)) * Real.log p
        ≤ (nOf m : ℝ) * ((intervalCost : ℝ) + εS m) := by
  obtain ⟨L,x,v,h0,hx,hL,he,hs⟩ := Bound.partition hc
  refine sharp_of_pointwise (fun q => (Bound.eStar q : ℝ))
    (Eventually.of_forall fun m p hp _ hN => Bound.prime_le m p hp hN)
    x v L 320 (by decide) ?_ hx ?_ he 40 (by norm_num) ?_ _ ?_
  · simpa [Bound.Point.val] using h0
  · simpa [Bound.Point.val] using hL
  · simpa using Bound.tail
  · norm_num [G,intervalCost] at hs ⊢
    linarith

/-- Combine the small primes with the integral for the remaining primes. -/
theorem arith_bound (hcert : IntegralBound) :
    ∃ εA : ℕ → ℝ, Tendsto εA atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, Real.log ((Arith.D m : ℚ) : ℝ)
      ≤ (G : ℝ) * Real.log ((nOf m).factorial : ℝ)
        + (nOf m : ℝ) * ((intervalCost : ℝ) + 20 * Real.log 2 + εA m) := by
  obtain ⟨εS, hεS, hsharp⟩ := sharp_bound hcert
  refine ⟨fun m => εS m + (40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m
      + 312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m, ?_, ?_⟩
  · have := (hεS.add tendsto_err1).add tendsto_err2
    rw [add_zero, add_zero] at this
    exact this
  · filter_upwards [hsharp] with m hm
    have hsplit := Arith.log_D_sub_le m
    have hn := nOf_pos m
    have e1 : (nOf m : ℝ) * ((40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m)
        = (40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 := by
      field_simp
    have e2 : (nOf m : ℝ) * (312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m)
        = 312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) := by
      field_simp
    have e3 : (nOf m : ℝ) * ((intervalCost : ℝ) + 20 * Real.log 2 + (εS m
        + (40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m
        + 312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m))
        = (nOf m : ℝ) * ((intervalCost : ℝ) + εS m) + 20 * (nOf m : ℝ) * Real.log 2
          + (nOf m : ℝ) * ((40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m)
          + (nOf m : ℝ) * (312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m) := by
      ring
    rw [e3, e1, e2]
    linarith
end BetaIrr.I3
