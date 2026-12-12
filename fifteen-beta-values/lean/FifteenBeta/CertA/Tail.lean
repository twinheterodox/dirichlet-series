module

public import FifteenBeta.CertA.Jump

@[expose] public section

namespace BetaIrr.Fifteen.CertA

lemma tail_f (x y : ℚ) : (f x y : ℚ) ≤ 36 + G*x := by
  have hn (b : ℕ × ℕ) : (N x y b : ℚ) ≤ 1 + (1 - 2 * ((b.1:ℚ) / 96))*x := by
    have h := Int.floor_le (y-offset (left b) x)
    have k := Int.floor_le (offset (right b) x-y)
    unfold N; push_cast
    unfold left right offset at *
    push_cast at *
    linarith
  have hc : 5/2 * x - 1 ≤ (C x y : ℚ) := by
    have h := Int.lt_floor_add_one (y-offset (-72,-1) x)
    have k := Int.floor_le (y-offset (168,-1) x)
    unfold C; push_cast
    unfold offset at *
    push_cast at *
    linarith
  have hs : (blocks.map fun b => (b.2 : ℚ) * (N x y b : ℚ)).sum ≤
      (blocks.map fun b => (b.2 : ℚ) + (b.2 : ℚ) * (1-2*((b.1:ℚ)/96)) * x).sum := by
    apply List.sum_le_sum
    intro b _
    rw [mul_assoc, ← mul_one_add]
    exact mul_le_mul_of_nonneg_left (hn b) (by positivity)
  rw [List.sum_map_add,List.sum_map_mul_right] at hs
  have hs' : (blocks.map fun b => (b.2 : ℚ)).sum = 31 := by
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using
      congrArg (Nat.cast : ℕ → ℚ) S_eq
  unfold f
  rw [Int.cast_sub, Int.cast_add, Int.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  linarith [congrArg (fun z => z*x) G_eq]

theorem tail (x : ℚ) (hx : (144:ℚ) ≤ x) :
    (eStar x : ℝ) ≤ 36 + (G:ℝ) * (Int.fract x : ℝ) := by
  have h : (best x : ℚ) ≤ 36 + G*x := by
    rcases best_cases x with h|⟨o,_,_,ho⟩
    · rw [h, Int.cast_zero]
      have := H1
      have hx0 : 0 < x := by linarith
      positivity
    · rw [← ho]; exact tail_f ..
  have hr : eStar x ≤ 36 + G * Int.fract x := by unfold eStar Int.fract; linarith
  exact_mod_cast hr

end BetaIrr.Fifteen.CertA
