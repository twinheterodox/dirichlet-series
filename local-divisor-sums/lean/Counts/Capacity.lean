module
public import Counts.Rows
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

def queries (n : ℕ) := {J ∈ n.primeFactors.powerset | #J ≤ 2}

theorem mem_queries {J : Face} {n : ℕ} :
    J ∈ queries n ↔ J ⊆ n.primeFactors ∧ #J ≤ 2 := by simp [queries]

def threshold (b : ℕ) := 100000000 * (b + 1)

def allowed (c : ℕ → ℕ) : Prop :=
  ∀ u, 0 < c u → threshold (c u) ≤ #u.primeFactors

def requests (n : ℕ) (c : ℕ → ℕ) : Finset ((_ : Face) × ℕ) :=
  (queries n).sigma fun J ↦ range (c (row n J))

theorem mem_requests {n : ℕ} {c : ℕ → ℕ} {r : (_ : Face) × ℕ} :
    r ∈ requests n c ↔ r.1 ∈ queries n ∧ r.2 < c (row n r.1) := by
  simp [requests]

private theorem queries_bound (n : ℕ) : #(queries n) ≤ 3 * (#n.primeFactors + 1)^2 := by
  let P := n.primeFactors
  have hs : queries n ⊆ (P.powersetCard 0 ∪ P.powersetCard 1) ∪ P.powersetCard 2 := by
    intro J h
    obtain ⟨hs, hc⟩ := mem_queries.mp h
    simp only [mem_union, mem_powersetCard, P, hs, true_and]
    omega
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_powersetCard, card_powersetCard, card_powersetCard, Nat.choose_zero_right,
    Nat.choose_one_right] at he
  apply he.trans
  change 1 + #P + (#P).choose 2 ≤ 3 * (#P + 1) ^ 2
  have := Nat.choose_le_pow (#P) 2
  nlinarith

theorem requests_bound {n : ℕ} (hn : 0 < n) {c : ℕ → ℕ} (hc : allowed c) :
    #(requests n c) ≤ 3 * (#n.primeFactors + 1)^2 * (#n.primeFactors / 100000000) := by
  rw [requests, card_sigma]
  refine le_trans (b := ∑ _ ∈ queries n, #n.primeFactors / 100000000) ?_ ?_
  · refine sum_le_sum fun J h ↦ ?_
    rw [card_range, Nat.le_div_iff_mul_le (by decide : 0 < 100000000)]
    by_cases he : 0 < c (row n J)
    · have hle := (hc _ he).trans
        (card_le_card (Nat.primeFactors_mono (row_dvd (mem_queries.mp h).1) hn.ne'))
      unfold threshold at hle
      omega
    · omega
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (queries_bound n)

private theorem room {m q : ℕ} (hm : 100000000 ≤ m) (hq : m ≤ 2 * q + 3) :
    32 * (3 * (m+1)^2 * (m / 100000000)) * 32 < (q-9).choose 3 := by
  have h1 : m + 1 ≤ 3 * (q-9+1-3) := by omega
  have h2 : 200000 * (m / 100000000) < q-9+1-3 := by omega
  have hp : 0 < (q-9+1-3) := by omega
  apply lt_of_mul_lt_mul_left _ (by decide : 0 ≤ (6 : ℕ))
  calc
    _ ≤ (3 * (q-9+1-3))^2 * (18432 * (m / 100000000)) := by
      rw [show 6 * (32 * (3 * (m+1)^2 * (m / 100000000)) * 32) =
        (m+1)^2 * (18432 * (m / 100000000)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = (q-9+1-3)^2 * (165888 * (m / 100000000)) := by ring
    _ < (q-9+1-3)^2 * (q-9+1-3) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = (q-9+1-3)^3 := by ring
    _ ≤ (q-9).descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl

theorem enough {n : ℕ} (hn : 0 < n) {c : ℕ → ℕ} (hc : allowed c) {J : Face}
    (hj : J ∈ queries n) (hpos : 0 < c (row n J)) {Q : Face}
    (hq : #n.primeFactors ≤ 2 * #Q + 3) {B : Family} (hb : #B ≤ 32 * #(requests n c)) :
    B.card * 32 < (Q.card - 9).choose 3 := by
  have hle := (hc _ hpos).trans
    (card_le_card (Nat.primeFactors_mono (row_dvd (mem_queries.mp hj).1) hn.ne'))
  unfold threshold at hle
  exact lt_of_le_of_lt (Nat.mul_le_mul_right 32
    (hb.trans (Nat.mul_le_mul_left _ (requests_bound hn hc)))) (room (by omega) hq)

end Counts
