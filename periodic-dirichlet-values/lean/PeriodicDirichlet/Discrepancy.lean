module

public import PeriodicDirichlet.Family
public import PeriodicDirichlet.Sides

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset AsymptoticBeta

variable {D q s δ : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ}

def rowValue (f : ZMod D → ℚ) (q : ℕ) (t : ℚ) : ℝ :=
  ∑ j ∈ range (q-1), if sample q j = t then (f (j+1):ℝ) else 0

def aggregate (W : Coeffs Q f δ s) (t : ℚ) :=
  ∑ i, (W.w i:ℝ) * rowValue f (W.x i) t

def sides (U : Finset ℕ) (W : Coeffs Q f δ s) (t : ↥(fractions U)) : ℝ × ℝ :=
  (aggregate W t.val, (-1:ℝ)^δ * aggregate W (1-t.val))

def discrepancy (f : ZMod D → ℚ) (δ : ℕ) (a : ZMod D) : ℚ :=
  f a - (-1:ℚ)^δ * f (-a)

theorem first_discrepancy (h : ¬Matches f δ) :
    ∃ j : ℕ, j < D ∧ discrepancy f δ (j+1) ≠ 0 ∧
      ∀ i < j, discrepancy f δ (i+1) = 0 := by
  classical
  unfold Matches at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hx : ∃ j : ℕ, j < D ∧ discrepancy f δ (j+1) ≠ 0 := by
    refine ⟨(-a-1).val,ZMod.val_lt _,?_⟩
    rw [ZMod.natCast_zmod_val,sub_add_cancel,discrepancy,neg_neg]
    exact sub_ne_zero.mpr ha
  refine ⟨Nat.find hx,(Nat.find_spec hx).1,(Nat.find_spec hx).2,?_⟩
  intro i hi
  exact of_not_not fun hn ↦ Nat.find_min hx hi ⟨hi.trans (Nat.find_spec hx).1,hn⟩

omit [NeZero D] in
theorem row_diff (hq : 0 < q) (hd : (q:ZMod D) = 0) (δ : ℕ) (t : ℚ) :
    rowValue f q t - (-1:ℝ)^δ * rowValue f q (1-t) =
      rowValue (discrepancy f δ) q t := by
  unfold rowValue
  rw [← sum_range_reflect (fun j ↦ if sample q j = 1-t then (f (j+1):ℝ) else 0),
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  have hr : sample q (q-1-1-j) = 1 - sample q j := by
    rw [sample,sample,Nat.cast_sub (by omega : j ≤ q-1-1),
      Nat.cast_sub (by omega : 1 ≤ q-1),Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    field_simp
    ring
  have he : (↑(q-1-1-j:ℕ):ZMod D)+1 = -((j:ZMod D)+1) := by
    rw [Nat.cast_sub (by omega : j ≤ q-1-1),Nat.cast_sub (by omega : 1 ≤ q-1),
      Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,hd]
    ring
  rw [hr,he]
  simp only [sub_right_inj,discrepancy]
  split <;> simp

omit [NeZero D] in
theorem last_gt (H : Family Q U f) (W : Coeffs Q f δ s) : D < W.x (Fin.last W.k) := by
  let i := Fin.last W.k
  by_contra! h
  have ht : ∑ j, W.w j = W.w i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    have hl := W.x.strictMono (lt_of_le_of_ne (Fin.le_last _) hj)
    have hd := Nat.le_of_dvd (H.positive _ (W.mem j)) (H.divides _ (W.mem j))
    exact (not_lt.mpr (h.trans hd) hl).elim
  exact W.last (ht.symm.trans W.zero)

end PeriodicDirichlet
