module

public import PeriodicDirichlet.Forms
public import AsymptoticBeta.Eliminate

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset BetaCommon

variable {D s n δ : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ} {c : Table n s}

omit [NeZero D] in
theorem split_weighted (W : Coeffs Q f δ s) (c : Table n s) :
    ∑ i, (W.w i:ℝ)*linearForm f (W.x i) c =
    (∑ i, (W.w i:ℝ)*(correction f (W.x i) c:ℝ)) +
      ∑ j, (∑ i, (c i j:ℝ)) * ((mixture W.x W.w (ord j):ℝ)*L f (ord j)) := by
  simp only [linearForm,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [scaled,← sum_mul,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast,
    mixture,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  conv_rhs => arg 2; rw [sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

omit [NeZero D] in
theorem eliminate (H : Family Q U f) (W : Coeffs Q f δ s)
    (hc : integralTable c) (hz : zeros (fractions U) c)
    (ho : ∀ j, ord j % 2 ≠ δ → ∑ i, c i j = 0)
    (hh : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    whole ((n.lcmUpto:ℝ)^s * ∑ i, (W.w i:ℝ)*linearForm f (W.x i) c) := by
  rw [split_weighted,mul_add,mul_sum,mul_sum]
  apply whole.add
  · apply whole.sum
    intro i
    obtain ⟨z,h⟩ := correction_integral H W i hc hz
    exact ⟨z,by simpa using congrArg (fun x : ℚ ↦ (x:ℝ)) h⟩
  apply whole.sum
  intro j
  by_cases h : ord j = 1 ∨ ord j % 2 ≠ δ
  · have h0 := h.elim (hh j) (ho j)
    rw [← Rat.cast_sum,h0,Rat.cast_zero,zero_mul,mul_zero]
    exact ⟨0,Int.cast_zero⟩
  push Not at h
  rw [← mul_assoc]
  exact (table_sum hc j).mul (W.clears _ (by have := ord_pos j;omega) (Nat.sub_le ..) h.2)

end PeriodicDirichlet
