module

public import EvenBeta.RowHeight
public import EvenBeta.DenominatorRate
import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! A uniform polynomial factor for the scaled row coefficients. -/

namespace EvenBeta

theorem scaledDelta_pos (d k : ℕ) : 0 < scaledDelta d k := by
  rw [scaledDelta, delta_eq_prod_lcm]
  exact Nat.mul_pos (by positivity)
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.lcmUpto_ne_zero _))

theorem scaledDelta_le {d e k l : ℕ} (hd : d ≤ e) (hk : k ≤ l) :
    scaledDelta d k ≤ scaledDelta e l := by
  apply Nat.le_of_dvd (scaledDelta_pos e l)
  exact (scaledDelta_dvd_of_depth_le hd).trans (scaledDelta_dvd hk)

/-- Bounds after the substitution (z=u-1), before clearing denominators. -/
theorem abs_integerRowCoeff_le {a n h : ℕ} (c : Fin a × Fin (n + 1) → ℤ)
    (M : ℕ) {p col k : ℕ} (hp : p ≤ h) {L : ℝ}
    (hL : 1 ≤ L) (hc : ∀ ij, |(c ij : ℝ)| ≤ L) :
    |(integerRowCoeff (h := h) c M p col k : ℝ)| ≤
      (scaledDelta (a + h) k : ℝ) *
        (2 * (a + h + 1 : ℕ) * ((k : ℝ) + 1) ^ 2 *
          (h.factorial : ℝ) * ((a + h + 1 : ℕ) : ℝ) ^ h * ((n : ℝ) + 1)) *
        L * (2 : ℝ) ^ (M + n) := by
  let B : ℤ := ⌈L⌉
  have hB₀ : 0 ≤ B := Int.ceil_nonneg (by linarith)
  have hB (ij : Fin a × Fin (n + 1)) : |c ij| ≤ B := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs]
    exact (hc ij).trans (Int.le_ceil _)
  have hBL : (B : ℝ) ≤ 2 * L := by
    have hh : (B : ℝ) < L + 1 := Int.ceil_lt_add_one _
    linarith
  let V : ℚ := (h.factorial : ℚ) * ((a + h + 1 : ℕ) : ℚ) ^ h *
    ((n : ℚ) + 1) * (B : ℚ) * (2 : ℚ) ^ (M + n)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hrow (i : Fin (a + h + 1)) (j : ℕ) : |(shiftedRowCoeff c M p i j : ℚ)| ≤ V := by
    have he := abs_shiftedRowCoeff_le c M p i j hB₀ hB
    have hfac : (i.val - p).ascFactorial p ≤ h.factorial * (a + h + 1) ^ h := by
      refine (Nat.ascFactorial_le_factorial_mul_pow _ _).trans (Nat.mul_le_mul (Nat.factorial_le hp) ?_)
      exact (Nat.pow_le_pow_left (by have := i.isLt; omega) p).trans
        (Nat.pow_le_pow_right (by omega) hp)
    have he' : |(shiftedRowCoeff c M p i j : ℚ)| ≤
        (((i.val - p).ascFactorial p : ℕ) : ℚ) * ((n : ℚ) + 1) * (B : ℚ) * (2 : ℚ) ^ (M + n) := by
      exact_mod_cast he
    refine he'.trans ?_
    dsimp [V]
    gcongr
    exact_mod_cast hfac
  have hbound := abs_rowProductCoeff_le (shiftedRowCoeff (h := h) c M p) col k hV hrow
  have he := congrArg (fun q : ℚ ↦ (q : ℝ)) (cast_integerRowCoeff (h := h) c M p col k)
  push_cast at he
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (scaledDelta (a + h) k : ℝ))]
  have hbound' : |(rowProductCoeff (shiftedRowCoeff (h := h) c M p) col k : ℝ)| ≤
      (a + h + 1 : ℕ) * ((k : ℝ) + 1) ^ 2 * (V : ℝ) := by exact_mod_cast hbound
  apply (mul_le_mul_of_nonneg_left hbound' (by positivity)).trans
  dsimp [V]
  push_cast
  calc
    _ ≤ (scaledDelta (a + h) k : ℝ) *
        (((a : ℝ) + h + 1) * ((k : ℝ) + 1) ^ 2 *
          ((h.factorial : ℝ) * ((a : ℝ) + h + 1) ^ h *
            ((n : ℝ) + 1) * (2 * L) * (2 : ℝ) ^ (M + n))) := by gcongr
    _ = _ := by ring

end EvenBeta
