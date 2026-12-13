module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/TwoAdicWindow.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import BetaIrrational.Arith.Legendre
public import Mathlib

@[expose] public section

noncomputable section

namespace Beta38.Arith.TwoAdic

open Finset BetaIrr.Arith

def tv (L : ℕ) (d : ℤ) : ℤ := if d = 0 then (L : ℤ) else (multiplicity 2 d.natAbs : ℤ)

theorem tv_neg (L : ℕ) (d : ℤ) : tv L (-d) = tv L d := by
  simp [tv, Int.natAbs_neg]

theorem tv_nonneg (L : ℕ) (d : ℤ) : 0 ≤ tv L d := by
  unfold tv; split_ifs <;> positivity

theorem tv_natCast {L : ℕ} {d : ℕ} (hd : d ≠ 0) : tv L (d : ℤ) = multiplicity 2 d := by
  simp [tv, hd]

theorem sumv_eq (A m : ℕ) :
    (∑ k ∈ range m, multiplicity 2 (A + 1 + k)) + multiplicity 2 A.factorial =
      multiplicity 2 (A + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_right_comm, ih, show A + (m + 1) = (A + m) + 1 by ring,
      Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
    ring_nf

theorem sumv_lower (A m L : ℕ) (hL : Nat.log 2 (A + m) ≤ L) :
    (m : ℤ) - L - 1 ≤ ((∑ k ∈ range m, multiplicity 2 (A + 1 + k) : ℕ) : ℤ) := by
  have h := sumv_eq A m
  have hl := legendre_lower (p := 2) (A + m)
  have hu := legendre_upper (p := 2) A
  have e : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
  rw [e, one_mul] at hl hu
  have : (Nat.log 2 (A + m) : ℤ) ≤ L := by exact_mod_cast hL
  have hc : ((A + m : ℕ) : ℤ) = (A : ℤ) + m := Nat.cast_add A m
  rw [hc] at hl
  omega

theorem sumv_upper (A m L : ℕ) (hL : Nat.log 2 A ≤ L) :
    ((∑ k ∈ range m, multiplicity 2 (A + 1 + k) : ℕ) : ℤ) ≤ (m : ℤ) + L + 1 := by
  have h := sumv_eq A m
  have hl := legendre_lower (p := 2) A
  have hu := legendre_upper (p := 2) (A + m)
  have e : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
  rw [e, one_mul] at hl hu
  have : (Nat.log 2 A : ℤ) ≤ L := by exact_mod_cast hL
  have hc : ((A + m : ℕ) : ℤ) = (A : ℤ) + m := Nat.cast_add A m
  rw [hc] at hu
  omega

theorem tvsum_pos (L A m : ℕ) :
    ∑ k ∈ range m, tv L ((A : ℤ) + 1 + k) = ((∑ k ∈ range m, multiplicity 2 (A + 1 + k) : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  have : ((A : ℤ) + 1 + k) = ((A + 1 + k : ℕ) : ℤ) := by simp only [Nat.cast_add, Nat.cast_one]
  rw [this, tv_natCast (by omega)]

theorem tvsum_neg (L A m : ℕ) :
    ∑ k ∈ range m, tv L (-((A : ℤ) + m) + k) =
      ((∑ k ∈ range m, multiplicity 2 (A + 1 + k) : ℕ) : ℤ) := by
  rw [← tvsum_pos L A m, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [← tv_neg]
  congr 1
  have : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - k := by omega
  rw [this]; ring

theorem tvsum_bounds (L : ℕ) (s : ℤ) (m R : ℕ) (hR : s.natAbs + m ≤ R) (hL : Nat.log 2 R ≤ L) :
    (m : ℤ) - L - 3 ≤ ∑ k ∈ range m, tv L (s + k) ∧ ∑ k ∈ range m, tv L (s + k) ≤ (m : ℤ) + L + 1 := by
  have hlog : ∀ x : ℕ, x ≤ R → Nat.log 2 x ≤ L := fun x hx => (Nat.log_mono_right hx).trans hL
  rcases lt_or_ge 0 s with hs | hs
  · -- s = A + 1
    obtain ⟨A, rfl⟩ : ∃ A : ℕ, s = (A : ℤ) + 1 := ⟨(s - 1).toNat, by omega⟩
    rw [tvsum_pos]
    have hA : A + m ≤ R := by omega
    exact ⟨by linarith [sumv_lower A m L (hlog _ hA)], by linarith [sumv_upper A m L (hlog A (by omega))]⟩
  rcases le_or_gt (s + m) 0 with hsm | hsm
  · -- s = −(A + m)
    obtain ⟨A, rfl⟩ : ∃ A : ℕ, s = -((A : ℤ) + m) := ⟨(-s - m).toNat, by omega⟩
    rw [tvsum_neg]
    have hA : A + m ≤ R := by omega
    exact ⟨by linarith [sumv_lower A m L (hlog _ hA)], by linarith [sumv_upper A m L (hlog A (by omega))]⟩
  · -- s = −B, m = B + 1 + m'
    obtain ⟨B, rfl⟩ : ∃ B : ℕ, s = -(B : ℤ) := ⟨(-s).toNat, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = B + 1 + m' := ⟨m - B - 1, by omega⟩
    rw [sum_range_add, sum_range_succ]
    have h1 : ∑ k ∈ range B, tv L (-(B : ℤ) + k) =
        ((∑ k ∈ range B, multiplicity 2 (0 + 1 + k) : ℕ) : ℤ) := by
      have := tvsum_neg L 0 B; simpa using this
    have h2 : tv L (-(B : ℤ) + (B : ℕ)) = L := by simp [tv]
    have h3 : ∑ k ∈ range m', tv L (-(B : ℤ) + ((B + 1 + k : ℕ) : ℤ)) =
        ((∑ k ∈ range m', multiplicity 2 (0 + 1 + k) : ℕ) : ℤ) := by
      rw [← tvsum_pos L 0 m']
      refine sum_congr rfl fun k _ => ?_
      congr 1; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; ring
    rw [h1, h2, h3]
    have hB : 0 + B ≤ R := by omega
    have hm' : 0 + m' ≤ R := by omega
    have l1 := sumv_lower 0 B L (hlog _ hB)
    have l2 := sumv_lower 0 m' L (hlog _ hm')
    have u1 := sumv_upper 0 B 0 (by simp)
    have u2 := sumv_upper 0 m' 0 (by simp)
    simp only [Nat.cast_zero, add_zero] at u1 u2
    have hc : ((B + 1 + m' : ℕ) : ℤ) = (B : ℤ) + 1 + m' := by simp only [Nat.cast_add, Nat.cast_one]
    rw [hc]
    constructor <;> linarith

theorem window_split (L : ℕ) (c : ℤ) (m : ℕ) :
    ∑ k ∈ range m, (tv L (c - k) + tv L (c + k + 1)) =
      ∑ k ∈ range m, tv L (-c + k) + ∑ k ∈ range m, tv L ((c + 1) + k) := by
  rw [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [← tv_neg]; ring_nf
  · refine sum_congr rfl fun k _ => ?_
    ring_nf

theorem window_lower (L : ℕ) (c : ℤ) (m R : ℕ) (hR : c.natAbs + m + 1 ≤ R) (hL : Nat.log 2 R ≤ L) :
    2 * (m : ℤ) - 2 * L - 6 ≤ ∑ k ∈ range m, (tv L (c - k) + tv L (c + k + 1)) := by
  rw [window_split]
  have h1 := (tvsum_bounds L (-c) m R (by rw [Int.natAbs_neg]; omega) hL).1
  have h2 := (tvsum_bounds L (c + 1) m R (by omega) hL).1
  linarith

theorem window_upper (L : ℕ) (c : ℤ) (m R : ℕ) (hR : c.natAbs + m + 1 ≤ R) (hL : Nat.log 2 R ≤ L) :
    ∑ k ∈ range m, (tv L (c - k) + tv L (c + k + 1)) ≤ 2 * (m : ℤ) + 2 * L + 2 := by
  rw [window_split]
  have h1 := (tvsum_bounds L (-c) m R (by rw [Int.natAbs_neg]; omega) hL).2
  have h2 := (tvsum_bounds L (c + 1) m R (by omega) hL).2
  linarith

end Beta38.Arith.TwoAdic
