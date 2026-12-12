module

public import UniformBeta.Criterion
public import BetaIntervals.SeedNonzero

@[expose] public section
namespace UniformBeta
open PoweredBeta hiding widths numerator filler trimmed poles seed expansion_exists
open PowerSeries Finset BetaCommon FifteenBeta.IntervalSeed
open FifteenBeta (trimmed)
noncomputable section

variable {q : ℕ}

def part (r : ℕ) (hq : 0 < q) (i : Pole 96) : ℚ :=
  ∑ j, (-1:ℚ)^i.val * derived (2*r+1) (trimmed hq) i j * signedSum i.val (PoweredBeta.order (2*r+1) j)

theorem seed_eq (r : ℕ) (hq : 0 < q) : seed r hq = -∑ i, part r hq i := by
  simp only [seed,rowConstant,Nat.cast_one,one_pow,mul_one,part,signedSum]

theorem ordinary (r : ℕ) (hq : 0 < q) (i : Pole 96) (hn : ¬ peak i.val) :
    localNorm P ((P:ℚ)^(22*q+2*r) * part r hq i) < 1 := by
  rw [part, mul_sum]
  apply localNorm_sum_lt_one
  intro j _
  let b := if i.val ≤ 33 then 1 else 0
  let s := PoweredBeta.order (2*r+1) j
  have he : (22*q+2*r) + 9*q = b + j.val + (s-b) := by
    unfold s PoweredBeta.order b; split <;> omega
  have h := localNorm_mul_lt (localNorm_mul_lt (localNorm_mul_lt (ordinary_bound hq i hn j)
    (ordinary_harmonic i s)) (localNorm_nat (p := P) ((s-1).choose (2*r+1-1))))
    (show localNorm P ((-1:ℚ)^i.val) ≤ 1 by simp [localNorm])
  have hu : (P:ℚ)^(22*q+2*r) =
      (P:ℚ)^b * ((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * (P:ℚ)^(s-b) := by
    rw [show (P:ℚ)^b * ((P:ℚ)^(9*q))⁻¹ * (P:ℚ)^j.val * (P:ℚ)^(s-b) =
      (P:ℚ)^b * (P:ℚ)^j.val * (P:ℚ)^(s-b) * ((P:ℚ)^(9*q))⁻¹ by ring,
      ← pow_add, ← pow_add, ← he, pow_add _ (22*q+2*r) (9*q), mul_assoc, mul_inv_cancel₀
        (by unfold P; positivity : (P:ℚ)^(9*q) ≠ 0), mul_one]
  rw [hu, derived]
  convert h using 2
  unfold b s; ring

theorem principal (r : ℕ) (hq : 0 < q) :
    Near ((P:ℚ)^(22*q+2*r) * (-seed r hq))
      (∑ i ∈ peaks, (P:ℚ)^(22*q+2*r) * part r hq i) := by
  rw [Near,seed_eq,neg_neg,mul_sum,← sum_sdiff_eq_sub (subset_univ peaks)]
  exact localNorm_sum_lt_one _ _ fun i hi ↦ ordinary r hq i (mt (peak_mem i).mpr (mem_sdiff.mp hi).2)

end
end UniformBeta
