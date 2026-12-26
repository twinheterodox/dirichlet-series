module
public import MobiusGap.Counting
@[expose] public section

/-! Select an arbitrary prescribed fraction of the primes in their ordinary order. -/
noncomputable section
open Finset Filter Real
namespace MobiusGap

abbrev Classifier := ℕ → Bool

def pick (P : Classifier) (p : ℕ) : ℝ := if P p then 1 else 0

def frequency (P : Classifier) (N : ℕ) : ℝ := ∑ p ∈ N.primesBelow, pick P p

def balanced (P : Classifier) (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, |frequency P N - δ * N.primesBelow.card| ≤ C

def rounds (δ : ℝ) (n : ℕ) := ⌊δ * n⌋₊

def split (δ : ℝ) (p : ℕ) : Bool :=
  decide (rounds δ p.primesBelow.card < rounds δ (p.primesBelow.card + 1))

variable {P Q : Classifier} {δ : ℝ}

theorem split_count (hd : 0 < δ) (hu : δ < 1) (N : ℕ) :
    frequency (split δ) N = (rounds δ N.primesBelow.card : ℝ) := by
  induction N with
  | zero => simp [frequency,Nat.primesBelow,rounds]
  | succ n ih =>
    unfold frequency at *
    rw [Nat.primesBelow_succ]
    by_cases hn : n.Prime
    · have hne : n ∉ n.primesBelow := by simp [Nat.mem_primesBelow]
      rw [ite_eq_left hn,sum_insert hne,ih,card_insert_of_notMem hne]
      let m := n.primesBelow.card
      have h₁ : rounds δ m ≤ rounds δ (m+1) := Nat.floor_mono (by push_cast; linarith)
      have h₂ : rounds δ (m+1) ≤ rounds δ m + 1 := by
        have he : δ * ((m+1:ℕ) : ℝ) < (rounds δ m : ℝ) + 2 := by
          unfold rounds
          push_cast
          linarith [Nat.lt_floor_add_one (δ * m)]
        have hf := Nat.floor_le (show 0 ≤ δ * ((m+1:ℕ) : ℝ) by positivity)
        have hc : rounds δ (m+1) < rounds δ m + 2 := by exact_mod_cast hf.trans_lt he
        omega
      change (if (decide (rounds δ m < rounds δ (m+1))) = true then (1:ℝ) else 0)
        + rounds δ m = (rounds δ (m+1) : ℝ)
      simp only [decide_eq_true_eq]
      split_ifs with h
      · rw [show rounds δ (m+1) = rounds δ m + 1 by omega]
        push_cast
        ring
      · rw [show rounds δ (m+1) = rounds δ m by omega,zero_add]
    · rwa [ite_eq_right hn]

theorem split_balanced (hd : 0 < δ) (hu : δ < 1) : balanced (split δ) δ := by
  refine ⟨1,fun N => ?_⟩
  rw [split_count hd hu,rounds,abs_le]
  have h := Nat.floor_le (show 0 ≤ δ * N.primesBelow.card by positivity)
  constructor <;> linarith [Nat.lt_floor_add_one (δ * N.primesBelow.card)]

theorem balanced.compl (h : balanced P δ) : balanced (fun n => !(P n)) (1-δ) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun N => ?_⟩
  have he : frequency (fun n => !(P n)) N + frequency P N = (N.primesBelow.card:ℝ) := by
    rw [frequency,frequency,← sum_add_distrib]
    have hx (p : ℕ) : pick (fun n => !(P n)) p + pick P p = 1 := by
      cases e : P p <;> simp [pick,e]
    simp [hx]
  rw [show frequency (fun n => !(P n)) N - (1-δ)*N.primesBelow.card =
      -(frequency P N - δ*N.primesBelow.card) by linarith,abs_neg]
  exact hC N

theorem balanced.modify (h : balanced P δ) {M : ℕ} (hm : ∀ p, M ≤ p → Q p = P p) :
    balanced Q δ := by
  obtain ⟨C,hC⟩ := h
  refine ⟨M+C,fun N => ?_⟩
  have he : |frequency Q N - frequency P N| ≤ (M:ℝ) := by
    rw [frequency,frequency,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ N.primesBelow, if p < M then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro p _
        by_cases hp : p < M
        · cases e : P p <;> cases f : Q p <;> simp [pick,e,f,hp]
        · simp [pick,hp,hm p (le_of_not_gt hp)]
      _ ≤ (M:ℝ) := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact Nat.cast_le.mpr ((card_le_card
          (show N.primesBelow.filter (fun p => p < M) ⊆ range M from
            fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range M))
  exact (abs_sub_le _ (frequency P N) _).trans (add_le_add he (hC N))

end MobiusGap
