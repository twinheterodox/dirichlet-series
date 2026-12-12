module

public import AsymptoticBeta.Rank
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter

/-- A translated grid and the integer translation index. -/
abbrev Atom (T : Finset ℚ) := ↥T × ℤ

def atom {T : Finset ℚ} (i : Atom T) : ℝ := i.2 + (i.1.val:ℝ)

def nextAtom (T : Finset ℚ) : Atom T ≃ Atom T where
  toFun i := (i.1, i.2 + 1)
  invFun i := (i.1, i.2 - 1)
  left_inv i := by simp
  right_inv i := by simp

theorem atom_next {T : Finset ℚ} (i : Atom T) : atom (nextAtom T i) = atom i + 1 := by
  change ((i.2 + 1 : ℤ):ℝ) + (i.1.val:ℝ) = _
  unfold atom
  push_cast
  ring

theorem atom_iterate {T : Finset ℚ} (i : Atom T) (k : ℕ) :
    (nextAtom T)^[k] i = (i.1, i.2 + (k:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    change (i.1, i.2 + (k:ℤ) + 1) = _
    rw [Nat.cast_succ, add_assoc]

theorem atom_injective {T : Finset ℚ} (hT : ∀ t ∈ T, 0 < t ∧ t < 1) :
    Function.Injective (@atom T) := by
  rintro ⟨a,m⟩ ⟨b,n⟩ he
  change (m:ℝ) + (a.val:ℝ) = (n:ℝ) + (b.val:ℝ) at he
  have ha : 0 < (a.val:ℝ) ∧ (a.val:ℝ) < 1 := by exact_mod_cast hT _ a.property
  have hb : 0 < (b.val:ℝ) ∧ (b.val:ℝ) < 1 := by exact_mod_cast hT _ b.property
  have h₁ : m < n + 1 := by exact_mod_cast (show (m:ℝ) < n + 1 by linarith)
  have h₂ : n < m + 1 := by exact_mod_cast (show (n:ℝ) < m + 1 by linarith)
  have h : m = n := by omega
  subst n
  have : a = b := Subtype.ext (by exact_mod_cast add_left_cancel he)
  rw [this]

theorem integer_atom {T : Finset ℚ} (i : Atom T) :
    ∃ z : ℤ, ((∏ t ∈ T, t.den : ℕ) : ℝ) * atom i = (z:ℝ) := by
  obtain ⟨m,hm⟩ := dvd_prod_of_mem Rat.den i.1.property
  refine ⟨(i.1.val.den:ℤ)*m*i.2 + (m:ℤ)*i.1.val.num,?_⟩
  have h : 0 < (i.1.val.den:ℝ) := by exact_mod_cast i.1.val.den_pos
  rw [hm, atom, Rat.cast_def]
  push_cast
  field_simp

theorem atom_separated {T : Finset ℚ} (hT : ∀ t ∈ T, 0 < t ∧ t < 1) :
    Separated (@atom T) := by
  let L : ℝ := ↑(∏ t ∈ T, t.den : ℕ)
  have hl : 0 < L := by
    unfold L
    exact_mod_cast (show 0 < ∏ t ∈ T, t.den from prod_pos fun t _ ↦ t.den_pos)
  refine ⟨1/L,by positivity,fun i j hij ↦ ?_⟩
  obtain ⟨m,hm⟩ := integer_atom i
  obtain ⟨n,hn⟩ := integer_atom j
  have h : L * (atom i - atom j) = ((m-n:ℤ):ℝ) := by
    rw [mul_sub, Int.cast_sub]
    exact congrArg₂ (· - ·) hm hn
  have hmn : m-n ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h
    exact hij (atom_injective hT (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')))
  rw [div_le_iff₀ hl, mul_comm, ← abs_of_pos hl, ← abs_mul, h]
  exact_mod_cast (show (1:ℤ) ≤ |m-n| by have := abs_pos.mpr hmn; omega)

end AsymptoticBeta
