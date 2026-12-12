module

public import UniformBeta.Criterion

@[expose] public section
namespace UniformBeta
open PoweredBeta (beta)

/-- An interval at power a and differentiation order 2r, and all its dilates. -/
def Successful (a r : ℕ) : Prop :=
  ∀ k : ℕ, ∃ s : ℕ, Even s ∧ 2*r*67^k+2 ≤ s ∧
    s ≤ (31*a+2*r)*67^k ∧ Irrational (beta s)

abbrev Table := List (ℕ × ℕ)

/-- The initial range is discrete, so the next interval may start one step
later. The upper bound is rounded down to an even integer. -/
def discrete (i : ℕ) : Table → Bool
  | [] => decide (300 ≤ i)
  | (a,r) :: l => decide (31*a+2*r ≤ 33*i) && discrete (r+1) l

/-- Adjacent intervals of the scaled range must touch without rounding. -/
def continuousBand (i : ℕ) : Table → Bool
  | [] => decide (300*67 < i)
  | (a,r) :: l => decide (10*(31*a+2*r) ≤ 299*i) && continuousBand r l

def Valid (l : Table) := ∀ a r, (a,r) ∈ l → Successful a r

theorem small {q i : ℕ} (l : Table) (h : discrete i l = true) (hl : Valid l)
    (hi : i ≤ q) (hq : q < 300) :
    ∃ s : ℕ, Even s ∧ 2*q+2 ≤ s ∧ s ≤ 2*(33*q/2) ∧ Irrational (beta s) := by
  induction l generalizing i with
  | nil => simp [discrete] at h; omega
  | cons p l ih =>
    obtain ⟨a,r⟩ := p
    simp only [discrete, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hr : q ≤ r
    · obtain ⟨s,he,hs,hu,hb⟩ := hl a r (by simp) 0
      simp only [pow_zero,mul_one] at hs hu
      obtain ⟨t,ht⟩ := he
      exact ⟨s,⟨t,ht⟩,by omega,by omega,hb⟩
    · exact ih h.2 (fun x y hx ↦ hl x y (List.mem_cons_of_mem _ hx)) (by omega)

theorem band {q i k : ℕ} (l : Table) (h : continuousBand i l = true) (hl : Valid l)
    (hi : i*67^k ≤ q) (hq : q ≤ 300*67*67^k) :
    ∃ s : ℕ, Even s ∧ 2*q+2 ≤ s ∧ 10*s ≤ 299*q ∧ Irrational (beta s) := by
  induction l generalizing i with
  | nil =>
    simp [continuousBand] at h
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < 67^k by positivity)
    omega
  | cons p l ih =>
    obtain ⟨a,r⟩ := p
    simp only [continuousBand, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hr : q ≤ r*67^k
    · obtain ⟨s,he,hs,hu,hb⟩ := hl a r (by simp) k
      rw [mul_assoc] at hs
      have hx := Nat.mul_le_mul_right (67^k) h.1
      rw [mul_assoc, mul_assoc 299] at hx
      exact ⟨s,he,by omega,by omega,hb⟩
    · exact ih h.2 (fun x y hx ↦ hl x y (List.mem_cons_of_mem _ hx)) (by omega)

theorem large (l : Table) (h : continuousBand 300 l = true) (hl : Valid l)
    {q : ℕ} (hq : 300 ≤ q) :
    ∃ s : ℕ, Even s ∧ 2*q+2 ≤ s ∧ 10*s ≤ 299*q ∧ Irrational (beta s) := by
  let k := Nat.log 67 (q/300)
  have hlower : 67^k ≤ q/300 := Nat.pow_log_le_self 67 (by omega)
  have hupper : q/300 < 67^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hupper
  apply band (q := q) (k := k) l h hl
  · omega
  · omega

end UniformBeta
