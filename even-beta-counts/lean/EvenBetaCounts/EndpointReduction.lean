module

public import EvenBetaCounts.LargeEndpoints
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace EvenBetaCounts

open FiniteCheck

theorem self_le_totientSum (k : ℕ) : k ≤ totientSum k := by
  calc
    k = ∑ _ ∈ Finset.Icc 1 k, (1 : ℕ) := by simp [Nat.card_Icc]
    _ ≤ totientSum k := Finset.sum_le_sum (fun d hd ↦ Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1)

private theorem self_le_countEndpoint (k : ℕ) : k ≤ countEndpoint k := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Nat.zero_le _
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have hf : (1 : ℝ) ≤ 33 + 45 / 2 * Real.log (k : ℝ) := by linarith
  have hh : (k : ℝ) ≤ (totientSum k : ℝ) := by exact_mod_cast self_le_totientSum k
  have hc := Nat.le_ceil ((totientSum k : ℝ) * (33 + 45/2 * Real.log (k : ℝ)))
  have hle := hh.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hf).trans hc)
  have hn : k ≤ ⌈(totientSum k : ℝ) * (33 + 45 / 2 * Real.log (k : ℝ))⌉₊ := by exact_mod_cast hle
  unfold countEndpoint
  omega

/-- The interval argument above 42170 uses only the uniform family theorem. -/
theorem unrounded_count_of_family
    (family : ∀ k : ℕ, 0 < k → k ≤ irrationalCount (countEndpoint k))
    {s : ℕ} (hs : 42170 ≤ s) (he : Even s) : countBound s ≤ (irrationalCount s : ℝ) := by
  classical
  have hex : ∃ k : ℕ, 26 ≤ k ∧ s < countEndpoint k := by
    exact ⟨s+1, by omega, (Nat.lt_succ_self s).trans_le (self_le_countEndpoint _)⟩
  let k := Nat.find hex
  have hk : 26 ≤ k := (Nat.find_spec hex).1
  have hsk : s < countEndpoint k := (Nat.find_spec hex).2
  have hp : countEndpoint (k-1) ≤ s := by
    by_cases h : k = 26
    · simpa [h, countEndpoint_twenty_five] using hs
    · by_contra hh
      exact (Nat.find_min hex (show k-1 < k by omega)) ⟨by omega, by omega⟩
  have hs2 : s ≤ countEndpoint k - 2 := by
    have h := countEndpoint_even k
    rw [Nat.even_iff] at he h
    omega
  have hs3 : 3 ≤ s := by omega
  have hb : countBound s < ((k-1 : ℕ) : ℝ) := by
    by_cases h : k ≤ 255
    · exact (countBound_monoOn hs3 (hs3.trans hs2) hs2).trans_lt
        (countBound_before_uniform_endpoint hk h)
    · exact countBound_before_large_endpoint (by omega) hs3 hs2
  exact hb.le.trans (by exact_mod_cast (family (k-1) (by omega)).trans (irrationalCount_mono hp))

private theorem roundedEndpoint_even {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 25) :
    Even (roundedEndpoint k) := by
  by_cases h : 11 ≤ k
  · rw [roundedEndpoint_eq_countEndpoint h h₂]
    exact countEndpoint_even _
  · have h₃ : k ≤ 10 := by omega
    interval_cases k <;> decide

private theorem roundedEndpoint_mem_sharper {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 10) :
    (k, roundedEndpoint k) ∈ sharperEndpoints := by
  interval_cases k <;> decide

/-- The rounded interval argument uses the sharper endpoints up to count ten,
the uniform family thereafter, and the unrounded theorem for large indices. -/
theorem rounded_count_of_endpoints
    (family : ∀ k : ℕ, 0 < k → k ≤ irrationalCount (countEndpoint k))
    (sharper : ∀ entry ∈ sharperEndpoints, entry.1 ≤ irrationalCount entry.2)
    {s : ℕ} (hs : 160 ≤ s) (he : Even s) : ⌊countBound s⌋₊ ≤ irrationalCount s := by
  by_cases hlarge : 42170 ≤ s
  · have h := (Nat.floor_le (countBound_nonneg s)).trans (unrounded_count_of_family family hlarge he)
    exact_mod_cast h
  classical
  have hlast : roundedEndpoint 25 = 42170 := by
    rw [roundedEndpoint_eq_countEndpoint (by decide) (by decide), countEndpoint_twenty_five]
  have hex : ∃ k : ℕ, 3 ≤ k ∧ s < roundedEndpoint k := ⟨25, by decide, by omega⟩
  let k := Nat.find hex
  have hk : 3 ≤ k := (Nat.find_spec hex).1
  have hsk : s < roundedEndpoint k := (Nat.find_spec hex).2
  have hkmax : k ≤ 25 := Nat.find_min' hex ⟨by decide, by omega⟩
  have hp : roundedEndpoint (k-1) ≤ s := by
    by_cases h : k = 3
    · simpa [h, roundedEndpoint] using hs
    · by_contra hh
      exact (Nat.find_min hex (show k-1 < k by omega)) ⟨by omega, by omega⟩
  have hcount : k - 1 ≤ irrationalCount s := by
    apply le_trans _ (irrationalCount_mono hp)
    by_cases h : k-1 ≤ 10
    · exact sharper _ (roundedEndpoint_mem_sharper (by omega) h)
    · rw [roundedEndpoint_eq_countEndpoint (by omega) (by omega)]
      exact family _ (by omega)
  have hst : s ≤ roundedEndpoint k - 2 := by
    have h := roundedEndpoint_even (by omega : 2 ≤ k) hkmax
    rw [Nat.even_iff] at h he
    omega
  apply floor_countBound_le_of_interval (by omega : 3 ≤ s) hst hcount
  rw [show k-1+1 = k by omega]
  exact countBound_before_rounded_endpoint hk hkmax

end EvenBetaCounts
