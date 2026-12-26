module
public import MobiusGap.Products
@[expose] public section

/-! Prescribe all primes below k, reject the rest below N, and retain the
old assignment beyond N. At the two ends the first constant can be made
arbitrarily small or arbitrarily large. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

variable {P : Classifier} {α β b : ℝ} {N k Y : ℕ}

def adjust (P : Classifier) (N k p : ℕ) :=
  if p < N then decide (p < k) else P p

theorem adjust_balanced (h : balanced P α) (N k : ℕ) :
    balanced (adjust P N k) α :=
  h.modify (M := N) fun _ hp => ite_eq_right (not_lt_of_ge hp)

theorem adjust_value (P : Classifier) (α : ℝ) (hk : k ≤ N) :
    eulerMean α (input (adjust P N k)) N = normalize α N * plus k := by
  rw [eulerMean,prod_mul_distrib,mul_comm]
  congr 1
  have hsub := Nat.primesBelow_mono hk
  unfold plus
  symm
  refine prod_subset_one_on_sdiff hsub ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := Nat.mem_primesBelow.mp h₁
    have h₅ : ¬p < k := fun hl => h₂ (Nat.mem_primesBelow.mpr ⟨hl,h₄⟩)
    simp [mass_input h₄,adjust,h₃,h₅]
  · intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesBelow.mp hp
    simp [mass_input hp',adjust,hl,hl.trans_le hk]

theorem mean_pos (P : Classifier) (α : ℝ) (N : ℕ) :
    0 < eulerMean α (input P) N := by
  apply prod_pos
  intro p hp
  have h := (Nat.mem_primesBelow.mp hp).2
  rw [mass_input h]
  exact mul_pos (by split; exacts [add_pos one_pos (r_pos h),one_pos])
    (rpow_pos_of_pos (sub_pos.mpr (r_lt h)) _)

theorem adjust_lim (h : Tendsto (eulerMean α (input P)) atTop (𝓝 b)) (hk : k ≤ N) :
    Tendsto (eulerMean α (input (adjust P N k))) atTop
      (𝓝 (normalize α N * plus k * (b / eulerMean α (input P) N))) := by
  refine (((h.div_const _).const_mul _)).congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hsub := Nat.primesBelow_mono hm
  rw [← adjust_value P α hk]
  have hz := (mean_pos P α N).ne'
  unfold eulerMean at hz
  unfold eulerMean
  rw [← prod_sdiff hsub (f := fun p => localMass p (powers (input P) p) * (1-r p)^α),
    ← prod_sdiff hsub (f := fun p => localMass p (powers (input (adjust P N k)) p) * (1-r p)^α),
    mul_div_cancel_right₀ _ hz,mul_comm]
  congr 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  have h₃ := (Nat.mem_primesBelow.mp h₁).2
  have h₄ : ¬p < N := fun hl => h₂ (Nat.mem_primesBelow.mpr ⟨hl,h₃⟩)
  simp [mass_input h₃,adjust,h₄]

theorem product_ceiling (hab : α + β = 1) (hy : Y ≤ N)
    (hp : ∀ p, p < Y → P p = true) :
    eulerMean α (input P) N * eulerMean β (output P) N ≤ square Y := by
  rw [eulerMean,eulerMean,← prod_mul_distrib]
  let w (p : ℕ) := if p < Y then 1-r p^2 else 1
  have he : square Y = ∏ p ∈ N.primesBelow, w p := by
    apply prod_subset_one_on_sdiff (Nat.primesBelow_mono hy)
    · intro p h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact ite_eq_right (fun hl => h₂ (Nat.mem_primesBelow.mpr ⟨hl,(Nat.mem_primesBelow.mp h₁).2⟩))
    · intro p h
      exact (ite_eq_left (Nat.mem_primesBelow.mp h).1).symm
  rw [he]
  apply Finset.prod_le_prod₀
  · intro p h
    have h₁ := (Nat.mem_primesBelow.mp h).2
    have h₂ := sub_pos.mpr (r_lt h₁)
    have h₃ := r_pos h₁
    rw [mass_input h₁,mass_output h₁]
    split <;> positivity
  · intro p h
    have h₁ := (Nat.mem_primesBelow.mp h).2
    have h₂ := sub_pos.mpr (r_lt h₁)
    rw [mass_input h₁,mass_output h₁,mul_mul_mul_comm,← rpow_add h₂,hab,rpow_one]
    by_cases hl : p < Y
    · simp [hp p hl,w,hl]
      nlinarith
    · cases e : P p
      · simp [w,hl,inv_mul_cancel₀ h₂.ne']
      · simp [w,hl]
        nlinarith [sq_nonneg (r p)]

end MobiusGap
