module

public import FifteenBeta.Kernel

@[expose] public section

namespace FifteenBeta

open PoweredBeta (Pole Expands pair gridPoint gridTerm polePoint valueAt valueAt_zero)

open Polynomial Finset
noncomputable section

/-- At an odd point in the zero pattern, one of the paired factors vanishes. -/
theorem zero_factor {d e i : ℕ} (hi : i < 120*d+e) {t : ℚ}
    (ht : t + (96*d:ℕ) = 2*(i:ℚ)+1 ∨ t + (96*d:ℕ) = -(2*(i:ℚ)+1)) :
    X - C t ∣ ∏ j ∈ range (120*d+e), pair (96*d) (2*(j:ℚ)+1) := by
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.mpr hi))
  apply dvd_iff_isRoot.mpr
  change (pair (96*d) _).eval t = 0
  simp only [pair, eval_mul, eval_add, eval_sub, eval_C, eval_X]
  rcases ht with h|h <;> rw [h] <;> ring

/-- The triple zeros of the unpowered numerator survive 2q derivatives. -/
theorem powered_zero {d e q : ℕ} (hq : 0 < q) {t : ℚ}
    (h : X - C t ∣ ∏ j ∈ range (120*d+e), pair (96*d) (2*(j:ℚ)+1)) :
    (X - C t)^(2*q+1) ∣ numerator d e ^ q := by
  apply dvd_trans (pow_dvd_pow (X - C t) (show 2*q+1 ≤ 3*q by omega))
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd h 3) _) _) q

theorem initial_zero {d q : ℕ} (hq : 0 < q)
    {c : Pole (96*d) → Fin (31*q) → ℚ} (hc : Expands (numerator d 1 ^ q) c)
    {l : ℕ} (hl : l ≤ 72*d) : gridTerm (2*q+1) 1 c l = 0 := by
  have ht (i : Pole (96*d)) : gridPoint 1 l ≠ polePoint i := by
    unfold gridPoint polePoint
    push_cast
    linarith [(Nat.cast_nonneg (α := ℚ) i.val), (Nat.cast_nonneg (α := ℚ) l)]
  have hz := zero_factor (d := d) (e := 1) (i := 48*d+l) (by omega)
    (t := gridPoint 1 l) (Or.inl (by unfold gridPoint; push_cast; ring))
  rw [gridTerm, valueAt_zero (show Odd (2*q+1) from ⟨q,rfl⟩) hc ht (powered_zero hq hz),
    Rat.cast_zero, mul_zero]

/-- Zeros used to regroup the rational corrections, valid also for the trimmed seed. -/
theorem correction_zero {d e q : ℕ} (hq : 0 < q)
    {c : Pole (96*d) → Fin (31*q) → ℚ} (hc : Expands (numerator d e ^ q) c)
    {l : ℕ} (hl : l < 96*d) : valueAt (2*q+1) c (-(2*(l:ℚ)+1)) = 0 := by
  apply valueAt_zero (show Odd (2*q+1) from ⟨q,rfl⟩) hc
  · intro i he
    unfold polePoint at he
    have h : (2:ℚ)*l+1 = 2*(i.val:ℚ) := by linarith
    have : 2*l+1 = 2*i.val := by exact_mod_cast h
    omega
  apply powered_zero hq
  by_cases hh : l < 48*d
  · apply zero_factor (i := 48*d-1-l) (by omega)
    left
    rw [Nat.cast_sub (by omega : l ≤ 48*d-1), Nat.cast_sub (by omega : 1 ≤ 48*d)]
    push_cast
    ring
  · apply zero_factor (i := l-48*d) (by omega)
    right
    rw [Nat.cast_sub (by omega : 48*d ≤ l)]
    push_cast
    ring

end
end FifteenBeta
