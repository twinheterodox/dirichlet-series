module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import FifteenBeta.Glue.Sharp
public import FifteenBeta.CertA.Partition
public import FifteenBeta.CertA.Tail

@[expose] public section

namespace UniformBeta
open BetaIrr.Fifteen
open Filter Topology Finset

def newCost : ℚ := 818/100

def NewBound : Prop := CertA.Chunk ⟨1, 1⟩ ⟨320, 1⟩ 34556557495

theorem better_sharp_bound (hc : NewBound) :
    ∃ εS : ℕ → ℝ, Tendsto εS atTop (𝓝 0) ∧
    ∀ᶠ m in atTop,
      ∑ p ∈ (Arith.primesD m).filter (fun p => p ≤ nOf m ∧ Arith.NN m < p ^ 2),
          ((Arith.Esharp m p : ℝ) - (G : ℝ) * ((nOf m / p : ℕ) : ℝ)) * Real.log p
        ≤ (nOf m : ℝ) * ((newCost : ℝ) + εS m) := by
  obtain ⟨L,x,v,h0,hx,hL,he,hs⟩ := CertA.partition hc
  refine sharp_of_pointwise (fun q => (CertA.eStar q : ℝ))
    (Eventually.of_forall fun m p hp _ hN => CertA.prime_le m p hp hN)
    x v L 320 (by decide) ?_ hx ?_ he 36 (by norm_num) ?_ _ ?_
  · simpa [CertA.Point.val] using h0
  · simpa [CertA.Point.val] using hL
  · intro x hx; simpa using CertA.tail x (le_trans (by norm_num) hx)
  · norm_num [G,newCost] at hs ⊢
    linarith

/-- Combine the small primes with the integral for the remaining primes. -/
theorem better_arith_bound (hcert : NewBound) :
    ∃ εA : ℕ → ℝ, Tendsto εA atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, Real.log ((Arith.D m : ℚ) : ℝ)
      ≤ (G : ℝ) * Real.log ((nOf m).factorial : ℝ)
        + (nOf m : ℝ) * ((newCost : ℝ) + 15 * Real.log 2 + εA m) := by
  obtain ⟨εS, hεS, hsharp⟩ := better_sharp_bound hcert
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
    have e3 : (nOf m : ℝ) * ((newCost : ℝ) + 15 * Real.log 2 + (εS m
        + (40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m
        + 312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m))
        = (nOf m : ℝ) * ((newCost : ℝ) + εS m) + 15 * (nOf m : ℝ) * Real.log 2
          + (nOf m : ℝ) * ((40 + 123 * ((Nat.log 2 (nOf m) : ℝ) + 1)) * Real.log 2 / nOf m)
          + (nOf m : ℝ) * (312 * (Nat.sqrt (Arith.NN m) : ℝ) * Real.log (Arith.NN m) / nOf m) := by
      ring
    rw [e3, e1, e2]
    linarith
end UniformBeta
