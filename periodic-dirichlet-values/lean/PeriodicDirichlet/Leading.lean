module

public import PeriodicDirichlet.Discrepancy

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset

variable {D q s δ : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ}

omit [NeZero D] in
theorem discrepancy_mem (H : Family Q U f) (hq : q ∈ Q) {j : ℕ}
    (hj : j+1 < q) (hne : discrepancy f δ (j+1) ≠ 0) :
    sample q j ∈ fractions U := by
  have hp := H.positive _ hq
  by_cases h : f (j+1) ≠ 0
  · simpa [sample] using H.cover q hq (j+1) (by omega) hj (by simpa using h)
  have h' : f (↑(q-(j+1):ℕ)) ≠ 0 := by
    rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one,H.cast_zero hq,zero_sub]
    intro he
    exact hne (by rw [discrepancy,not_not.mp h,he,mul_zero,sub_zero])
  have ht := H.reflect _ (H.cover q hq _ (by omega) (by omega) h')
  rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one] at ht
  convert ht using 1
  unfold sample
  field_simp
  ring

theorem leading_discrepancy (H : Family Q U f) (W : Coeffs Q f δ s) (h : ¬ Matches f δ) :
    ∃ t, (sides U W t).1 ≠ (sides U W t).2 := by
  obtain ⟨j,hj,hne,hm⟩ := first_discrepancy h
  let i := Fin.last W.k
  let q := W.x i
  have hp : 0 < q := H.positive _ (W.mem i)
  have hl : j+1 < q := by have : D < q := last_gt H W;omega
  let t := sample q j
  have ht : t ∈ fractions U := discrepancy_mem H (W.mem i) hl hne
  refine ⟨⟨t,ht⟩,?_⟩
  change aggregate W t ≠ (-1:ℝ)^δ * aggregate W (1-t)
  apply sub_ne_zero.mp
  have he : aggregate W t - (-1:ℝ)^δ * aggregate W (1-t) =
      ∑ b, (W.w b:ℝ) * rowValue (discrepancy f δ) (W.x b) t := by
    unfold aggregate
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← row_diff (H.positive _ (W.mem b)) (H.cast_zero (W.mem b))]
    ring
  rw [he,sum_eq_single_of_mem i (mem_univ _)]
  · apply mul_ne_zero (Int.cast_ne_zero.mpr W.last)
    unfold rowValue
    rw [sum_eq_single_of_mem j (mem_range.mpr (by change j < q-1;omega))]
    · rw [ite_eq_left (show sample (W.x i) j = t from rfl)]
      exact Rat.cast_ne_zero.mpr hne
    intro a _ ha
    apply ite_eq_right
    intro hx
    change sample q a = sample q j at hx
    unfold sample at hx
    apply ha
    exact_mod_cast add_right_cancel ((div_left_inj₀ (by positivity : (q:ℚ) ≠ 0)).mp hx)
  intro b _ hb
  have hlt : W.x b < q := W.x.strictMono (lt_of_le_of_ne (Fin.le_last _) hb)
  have hb' := H.positive _ (W.mem b)
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun a _ ↦ ?_
  split
  case isFalse => rfl
  case isTrue h =>
    change sample (W.x b) a = sample q j at h
    unfold sample at h
    have he := (div_eq_div_iff (by positivity) (by positivity)).mp h
    have ha : a < j := by
      by_contra! hn
      have he' : ((j:ℚ)+1)*W.x b < ((a:ℚ)+1)*q := by
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (show (j:ℚ)+1 ≤ a+1 by exact_mod_cast Nat.add_le_add_right hn 1) (by positivity))
          (mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by positivity))
      exact he'.ne he.symm
    rw [hm a ha,Rat.cast_zero]

end PeriodicDirichlet
