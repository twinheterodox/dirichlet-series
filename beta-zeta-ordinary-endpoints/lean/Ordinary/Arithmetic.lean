module

public import Ordinary.Quotient
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section
namespace Ordinary
open Finset

abbrev Dyadic := AlgebraicClosure ℚ_[2]

abbrev GroupData (N : ℕ) := Dyadic → (Fin N → Dyadic) → Prop

def eigen {N : ℕ} (t : Dyadic) (i : Fin N) := t^(i.val+1)

/-- Closed image in the product of triangular blocks. V is its vector kernel. -/
def Blocks {N : ℕ} (H : GroupData N) (V : Submodule Dyadic (Fin N → Dyadic)) : Prop :=
  (∀ t, t ≠ 0 → ∃ v, H t v) ∧
  (∀ v, v ∈ V ↔ H 1 v) ∧
  (∀ t v s w, H t v → H s w → H (t*s) (fun i => v i + eigen t i * w i)) ∧
  ∀ t v w, H t v → H t w → v-w ∈ V

def SplitsAt {N : ℕ} (H : GroupData N) (i : Fin N) :=
  ∃ c : Dyadic, ∀ t v, H t v → v i = c * (eigen t i - 1)

/-- Kummer valuation at index one and injectivity of realization at higher indices. -/
def Transfer {N : ℕ} (H : GroupData N) (d : Fin N → ℂ) : Prop :=
  ∀ i, SplitsAt H i →
    if i.val = 0 then ∃ s : ℕ, ∀ h : ℕ, (2:ℕ)^h ∣ 2^s
    else ∃ q : ℚ, d i = (q:ℂ) * tau^(i.val+1)

/-- Specialized external realization and orbit hypotheses for finite initial segments.
One torus dimension accounts for the separate Tate summand. -/
def SectionThree : Prop :=
  ∀ (N : ℕ) (d : Fin N → ℂ), (∀ i, Presented i.val (d i)) →
    ∃ (H : GroupData N) (V : Submodule Dyadic (Fin N → Dyadic)),
      Blocks H V ∧ Transfer H d ∧
      (↑(Module.finrank Dyadic V + 1) : Cardinal) ≤
        Algebra.trdeg AlgC ↥(IntermediateField.adjoin AlgC (insert tau (Set.range d)))

variable {N : ℕ} {H : GroupData N} {V : Submodule Dyadic (Fin N → Dyadic)}

theorem eigen_ne (i : Fin N) : eigen 2 i ≠ 1 := by
  have h : (1:ℕ) < 2^(i.val+1) := Nat.one_lt_two_pow (by omega)
  unfold eigen
  exact_mod_cast h.ne'

theorem eigen_inj : Function.Injective (eigen (N:=N) 2) := by
  intro i j h
  unfold eigen at h
  have he : (2:ℕ)^(i.val+1) = 2^(j.val+1) := by exact_mod_cast h
  exact Fin.ext (Nat.add_right_cancel ((Nat.pow_right_injective (by decide : 1 < 2)) he))

theorem absent_splits (hb : Blocks H V) (i : Fin N) (hz : ∀ u ∈ V, u i = 0) :
    SplitsAt H i := by
  obtain ⟨v,hv⟩ := hb.1 2 (by norm_num)
  refine ⟨v i / (eigen 2 i - 1),fun t w hw => ?_⟩
  have a := hb.2.2.1 _ _ _ _ hv hw
  have b := hb.2.2.1 _ _ _ _ hw hv
  rw [mul_comm] at b
  have h := hz _ (hb.2.2.2 _ _ _ a b)
  simp only [Pi.sub_apply] at h
  field_simp [sub_ne_zero.mpr (eigen_ne i)]
  linear_combination h

theorem stable (hb : Blocks H V) (u : Fin N → Dyadic) (hu : u ∈ V) :
    (fun i => eigen 2 i * u i) ∈ V := by
  obtain ⟨v,hv⟩ := hb.1 2 (by norm_num)
  have a := hb.2.2.1 _ _ _ _ hv ((hb.2.1 u).mp hu)
  rw [mul_one] at a
  simpa [show (fun i => v i + eigen 2 i * u i) = v + (fun i => eigen 2 i * u i) by rfl]
    using hb.2.2.2 _ _ _ a hv

end Ordinary
