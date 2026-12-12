module

public import PeriodicDirichlet.Algebraic
public import PeriodicDirichlet.Lindemann
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open scoped Real
variable {D : ℕ} [NeZero D] {f : ZMod D → ℚ} {δ j : ℕ}

theorem pi_trans : Transcendental Qbar (π:ℂ) := by
  have ht : Transcendental ℤ (π:ℂ) :=
    (transcendental_algebraMap_iff (R := ℤ) (algebraMap ℝ ℂ).injective).mpr
      Real.transcendental_pi
  have htQ : Transcendental ℚ (π:ℂ) := fun h ↦ ht ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h)
  exact htQ.extendScalars Qbar

theorem independent (hf : Matches f δ) :
    LinearIndependent Qbar (fun j : exponents f δ ↦ (L f j.val : ℂ)) := by
  have ha (j : exponents f δ) : ∃ a : Qbar, (L f j.val : ℂ) = a.val * (π:ℂ)^j.val :=
    proportional hf j.property.2.1 j.property.1
  choose a h using ha
  have hn (j : exponents f δ) : a j ≠ 0 := by
    intro he
    exact j.property.2.2 (by simpa [he] using h j)
  let b (j : exponents f δ) := Units.mk0 (a j) (hn j)
  have hi := (independent_powers pi_trans).comp (fun j : exponents f δ ↦ j.val) Subtype.val_injective
  have hb := hi.units_smul b
  convert hb using 1
  funext j
  exact h j

theorem matching_irrational (hf : Matches f δ) (h : 2 ≤ j) (hj : j % 2 = δ)
    (hn : L f j ≠ 0) : Irrational (L f j) := by
  obtain ⟨a,ha⟩ := proportional hf hj h
  have hne : (a.val:ℂ) ≠ 0 := by
    intro he
    exact hn (by simpa [he] using ha)
  rintro ⟨q,hq⟩
  have hp : (π:ℂ)^j ∈ Qbar := by
    rw [← mul_div_cancel_left₀ ((π:ℂ)^j) hne,← ha,← hq]
    exact Qbar.div_mem (by simp) a.property
  exact ((pi_trans.pow (by omega : 0 < j)) (show IsAlgebraic Qbar ((π:ℂ)^j) from
    by simpa using (isAlgebraic_algebraMap (R := Qbar) (A := ℂ) ⟨_,hp⟩)))

end PeriodicDirichlet
