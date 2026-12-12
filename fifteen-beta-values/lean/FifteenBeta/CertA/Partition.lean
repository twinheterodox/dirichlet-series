module

public import FifteenBeta.CertA.Chunk
public import FifteenBeta.CertA.CellProof

@[expose] public section

namespace BetaIrr.Fifteen.CertA
open Finset

def Partition (a b : Point) (u : ℤ) : Prop :=
  ∃ (L : ℕ) (x v : ℕ → ℝ), x 0 = a.val ∧ (∀ i < L, x i < x (i+1)) ∧ x L = b.val ∧
    (∀ i < L, ∀ q : ℚ, x i < q → (q:ℝ) < x (i+1) → (eStar q : ℝ) ≤ v i) ∧
    ∑ i ∈ range L, v i * (1 / x i - 1 / x (i+1)) ≤ (u:ℝ) / 4294967296

theorem partition {a b : Point} {u : ℤ} (h : Chunk a b u) : Partition a b u := by
  obtain ⟨cs,h⟩ := h
  induction cs generalizing a u with
  | nil =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨0,fun _ => a.val,fun _ => 0,rfl,?_,?_,?_,?_⟩ <;> simp [h.1,h.2]
  | cons c cs ih =>
    rw [checks, Bool.and_eq_true] at h
    obtain ⟨L,x,v,h0,hlt,hl,hq,hs⟩ := ih h.2
    have hc := h.1
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨ha,ha'⟩,hb⟩,hb'⟩,hab⟩,hu⟩,hh⟩ := hc
    have he : a.val < c.stop.val := by
      unfold Point.val
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hab
    let xx : ℕ → ℝ := fun i => Nat.casesOn i (a.val:ℝ) x
    let vv : ℕ → ℝ := fun i => Nat.casesOn i ((c.height:ℝ) / 16) v
    refine ⟨L+1,xx,vv,rfl,?_,hl,?_,?_⟩
    · rintro (_|i) hi
      · change (a.val:ℝ) < x 0
        rw [h0]
        exact_mod_cast he
      exact hlt i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi q hx hy
      · change (a.val:ℝ) < (q:ℝ) at hx
        change (q:ℝ) < x 0 at hy
        rw [h0] at hy
        change (eStar q:ℝ) ≤ (c.height:ℝ)/16
        exact_mod_cast bounded_le a c.stop ha hb ha' hb' c.height hh q
          (by exact_mod_cast hx) (by exact_mod_cast hy)
      exact hq i (Nat.lt_of_succ_lt_succ hi) q hx hy
    · rw [sum_range_succ']
      change (∑ i ∈ range L, v i * (1 / x i - 1 / x (i+1))) +
        (c.height:ℝ)/16 * (1 / (a.val:ℝ) - 1 / x 0) ≤ _
      rw [h0]
      rw [Int.cast_sub] at hs
      linarith [cost a c.stop ha' hb' c.height c.units hu]

end BetaIrr.Fifteen.CertA
