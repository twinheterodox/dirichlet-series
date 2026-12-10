module

public import EvenBeta.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! The Laurent expansion converges to the rational function outside the
circle containing its poles. Write the expansion in the variable `z = 1/t`
so that the proof uses a power series in the unit disc of the geometric
factor. -/

namespace EvenBeta

/-- The rational function expressed as a sum over its allowed poles. -/
noncomputable def rationalFunction {a n : ℕ} (c : Fin a × Fin (n + 1) → ℤ) (t : ℂ) : ℂ :=
  ∑ ij, (c ij : ℂ) / (t + (ij.2.val : ℂ)) ^ (ij.1.val + 1)

private theorem hasSum_laurentEntry (i j : ℕ) (z : ℂ)
    (hz : ‖(j : ℂ) * z‖ < 1) :
    HasSum (fun ν : ℕ ↦ (laurentEntry ν i j : ℂ) * z ^ (ν + 1))
      ((z / (1 + (j : ℂ) * z)) ^ (i + 1)) := by
  let f (ν : ℕ) := (laurentEntry ν i j : ℂ) * z ^ (ν + 1)
  have hz' : ‖(-(j : ℂ)) * z‖ < 1 := by simpa only [neg_mul, norm_neg] using hz
  have hprefix : (∑ k ∈ Finset.range i, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hi : ¬ i ≤ k := Nat.not_le_of_lt (Finset.mem_range.mp hk)
    simp [f, laurentEntry, hi]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one i hz').mul_left (z ^ (i + 1))
  have hs : HasSum (fun k ↦ f (k + i)) ((z / (1 + (j : ℂ) * z)) ^ (i + 1)) := by
    convert h using 1
    · funext k
      have hki : i ≤ k + i := Nat.le_add_left i k
      have hk : k + i - i = k := Nat.add_sub_cancel_right k i
      simp only [f, laurentEntry, ite_eq_left hki, hk, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, Int.cast_neg, mul_pow]
      rw [show k + i + 1 = k + (i + 1) by omega, pow_add]
      ring
    · simp only [div_pow, neg_mul, sub_neg_eq_add, mul_one_div]
  have hs' := (hasSum_nat_add_iff i).mp hs
  simpa only [hprefix, add_zero] using hs'

private theorem inv_div_one_add {t : ℂ} (ht : t ≠ 0) (j : ℕ) :
    t⁻¹ / (1 + (j : ℂ) * t⁻¹) = (t + (j : ℂ))⁻¹ := by
  have h : 1 + (j : ℂ) * t⁻¹ = (t + (j : ℂ)) * t⁻¹ := by
    rw [add_mul, mul_inv_cancel₀ ht]
  rw [h, div_mul_eq_div_div_swap, div_self (inv_ne_zero ht), one_div]

theorem hasSum_laurentEntry_at_inv {t : ℂ} {j : ℕ} (ht : (j : ℝ) < ‖t‖) (i : ℕ) :
    HasSum (fun ν : ℕ ↦ (laurentEntry ν i j : ℂ) / t ^ (ν + 1))
      (1 / (t + (j : ℂ)) ^ (i + 1)) := by
  have hp : 0 < ‖t‖ := (Nat.cast_nonneg j).trans_lt ht
  have ht₀ : t ≠ 0 := norm_pos_iff.mp hp
  have hb : ‖(j : ℂ) * t⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast, norm_inv, ← div_eq_mul_inv]
    exact (div_lt_one₀ hp).mpr ht
  have hs := hasSum_laurentEntry i j t⁻¹ hb
  simpa only [inv_div_one_add ht₀, inv_pow, one_div, div_eq_mul_inv, one_mul] using hs

/-- Laurent expansion outside the poles, including its convergence. -/
theorem hasSum_rationalFunction {a n : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) {t : ℂ} (ht : (n : ℝ) < ‖t‖) :
    HasSum (fun ν : ℕ ↦ (laurentCoeff c ν : ℂ) / t ^ (ν + 1))
      (rationalFunction c t) := by
  have h (ij : Fin a × Fin (n + 1)) :
      HasSum (fun ν : ℕ ↦ (laurentEntry ν ij.1 ij.2 : ℂ) * c ij / t ^ (ν + 1))
        ((c ij : ℂ) / (t + (ij.2.val : ℂ)) ^ (ij.1.val + 1)) := by
    have hj : (ij.2.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ ij.2.isLt
    have hs := (hasSum_laurentEntry_at_inv (hj.trans_lt ht) ij.1.val).mul_left (c ij : ℂ)
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_assoc,
      mul_left_comm (c ij : ℂ) (laurentEntry _ _ _ : ℂ)] using hs
  have hs := hasSum_sum (s := Finset.univ) (fun ij _ ↦ h ij)
  simpa only [laurentCoeff, rationalFunction, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    using hs

end EvenBeta
