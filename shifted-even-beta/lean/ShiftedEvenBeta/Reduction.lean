module

public import ShiftedEvenBeta.Basic
public import BetaCommon.Reduction

@[expose] public section

namespace ShiftedEvenBeta

/-- Rows in the shifted construction use the bases 1, 3, …, 2k+1. -/
def oddBase {k : ℕ} (b : Fin (k + 1)) := 2 * b.val + 1

abbrev ShiftedForms (m s k : ℕ) :=
  BetaCommon.CountForms (indices m s) (oddBase (k := k)) beta

theorem mem_indices {j m s : ℕ} :
    j ∈ indices m s ↔ m < 2 * j ∧ 2 * j ≤ s := by
  rw [indices, Finset.mem_Icc]
  omega

/-- Cancellation on the shifted range, including the single-row case k=0. -/
theorem count_of_forms {m s k : ℕ} (hs : m + 2 * k ≤ s)
    (f : ShiftedForms m s k) : k + 1 ≤ irrationalCount m s := by
  apply BetaCommon.count_of_countForms _ _ _ f
  · rw [indices, Nat.card_Icc]
    omega
  · intro i j h
    apply Fin.ext
    simp only [oddBase, Fin.val_castSucc] at h
    omega
  · intro i
    exact Nat.succ_pos _

theorem count_mono {m s t : ℕ} (hst : s ≤ t) :
    irrationalCount m s ≤ irrationalCount m t := by
  classical
  unfold irrationalCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, mem_indices] at hj ⊢
  exact ⟨⟨hj.1.1, hj.1.2.trans hst⟩, hj.2⟩

theorem multiplier_one : multiplier 1 = 19 := by
  have h : oddTotientSum 1 = 1 := by decide
  unfold multiplier
  rw [h]
  norm_num

theorem one_of_interval {m : ℕ}
    (h : 1 ≤ irrationalCount m (multiplier 1 * m - 1)) :
    1 ≤ irrationalCount m (19 * m - 1) := by
  rwa [multiplier_one] at h

/-- The rounding error costs strictly less than two in the last exponent. -/
theorem sharpEndpoint_lt {m : ℕ} (hm : Odd m) :
    100 * sharpEndpoint m < 1858 * m := by
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm.pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  let y := (879 * (m : ℝ) - 50) / 100
  have h : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by unfold y; linarith)
  have hc : 200 * ⌈y⌉₊ < 1758 * m + 100 := by
    have hr : (200 : ℝ) * ⌈y⌉₊ < 1758 * m + 100 := by unfold y at *; linarith
    exact_mod_cast hr
  change 100 * (m - 1 + 2 * ⌈y⌉₊) < _
  omega

end ShiftedEvenBeta
