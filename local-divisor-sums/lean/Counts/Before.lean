module
public import Counts.Obstruction
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

theorem chance_union {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ n ∈ Ioc X (2*X), P n → Q n ∨ R n) :
    chance X P ≤ chance X Q + chance X R := by
  refine (chance_mono (Q := fun n ↦ Q n ∨ R n) h).trans ?_
  rw [chance_mass, chance_mass, chance_mass, ← add_div]
  exact div_le_div_of_nonneg_right (mass_or _ _ _) (by positivity)

def margin (X : ℕ) := 58 * tol (stage X - 1)

theorem margin_limit : Tendsto margin atTop (𝓝 0) := by
  have h : Tendsto (fun X ↦ stage X - 1) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [stage_top.eventually (eventually_ge_atTop (k+1))] with X hx
    omega
  have ht := (tol_limit.comp h).const_mul 58
  rw [mul_zero] at ht
  exact ht

def bracket (r : ℕ) (a : ℝ) := ∀ᶠ X in atTop,
  a - margin X ≤ chance X (fits (table correction) ordinary r) ∧
  ∀ A, chance X (fits (table correction) A r) ≤ a + margin X

theorem before : bracket 0 1 ∧ bracket 1 targetRate ∧ bracket 2 0 := by
  rw [bracket, bracket, bracket, ← eventually_and, ← eventually_and]
  filter_upwards [eventually_ge_atTop (cut 1)] with X hx
  have hp : 0 < X := lt_of_lt_of_le (by decide) ((cut_growth 1).trans hx)
  have ha {n : ℕ} (hn : n ∈ Ioc X (2*X)) := draw_bounds hx hn
  obtain ⟨he,h1,h2⟩ := control_from (stage_bounds hx).1
  have ht := tol_anti (show stage X - 1 ≤ stage X by omega)
  have hpos := tol_pos (stage X - 1)
  have hm : margin X = 58 * tol (stage X - 1) := rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have h : chance X (fun n ↦ ¬exceptional (stage X) ordinary n) ≤
        chance X (fits (table correction) ordinary 0) :=
      chance_mono fun n hn ↦ direct_match (ha hn).1 (ha hn).2
    rw [chance_not hp] at h
    linarith [he ordinary]
  · intro A
    linarith [chance_le_one X (fits (table correction) A 0)]
  · have h : chance X (gate (stage X+2)).hit ≤ chance X (fits (table correction) ordinary 1)
        + chance X (exceptional (stage X) ordinary) :=
      chance_union fun n hn hg ↦ or_iff_not_imp_right.mpr fun e ↦
        single_match (ha hn).1 (ha hn).2 e hg
    linarith [he ordinary]
  · intro A
    have h : chance X (fits (table correction) A 1) ≤ chance X (gate (stage X)).hit +
        chance X (exceptional (stage X) A) :=
      chance_union fun n hn hf ↦ or_iff_not_imp_right.mpr fun e ↦
        single_upper (ha hn).1 (ha hn).2 e hf
    linarith [he A]
  · linarith [chance_nonneg X (fits (table correction) ordinary 2)]
  · intro A
    have h : chance X (fits (table correction) A 2) ≤ chance X (exceptional (stage X) A) :=
      chance_mono fun _ hn ↦ pair_upper (ha hn).1 (ha hn).2
    linarith [he A]

end Counts
