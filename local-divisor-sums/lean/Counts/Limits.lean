module
public import Counts.Rounding
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

theorem floor_top : Tendsto (fun X : ℝ ↦ ⌊X⌋₊) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (n : ℝ)] with X hx
  exact Nat.le_floor hx

theorem round_limit : Tendsto (fun X : ℝ ↦ (3:ℝ) / ⌊X⌋₊) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp floor_top)

theorem ordinary_pos : 0 ∉ ordinary := by simp [ordinary]

theorem opt_lower (F : ℕ → ℕ) (r : ℕ) (X : ℝ) :
    probability X (fits F ordinary r) ≤ optimum F r X := by
  unfold optimum
  refine le_ciSup (f := fun A : {A : Set ℕ // 0 ∉ A} ↦ probability X (fits F A.val r)) ?_
    ⟨ordinary,ordinary_pos⟩
  exact ⟨1,Set.forall_mem_range.mpr fun _ ↦ prob_le _ _⟩

theorem limits {r : ℕ} {a : ℝ} (h : bracket r a) :
    Tendsto (fun X ↦ probability X (fits (table correction) ordinary r)) atTop (𝓝 a) ∧
    Tendsto (optimum (table correction) r) atTop (𝓝 a) := by
  let B := table correction
  have : Nonempty {A : Set ℕ // 0 ∉ A} := ⟨⟨ordinary,ordinary_pos⟩⟩
  have h0 := (margin_limit.comp floor_top).add round_limit
  rw [zero_add] at h0
  have l := (tendsto_const_nhds (x := a)).sub h0
  have u := (tendsto_const_nhds (x := a)).add h0
  rw [sub_zero] at l
  rw [add_zero] at u
  have bounds : ∀ᶠ X : ℝ in atTop,
      a - (margin ⌊X⌋₊ + 3 / ⌊X⌋₊) ≤ probability X (fits B ordinary r) ∧
      optimum B r X ≤ a + (margin ⌊X⌋₊ + 3 / ⌊X⌋₊) := by
    filter_upwards [eventually_ge_atTop 0, floor_top.eventually (eventually_gt_atTop 0),
      floor_top.eventually h] with X hx hk hb
    change 0 < ⌊X⌋₊ at hk
    change a - margin ⌊X⌋₊ ≤ chance ⌊X⌋₊ (fits B ordinary r) ∧
      ∀ A, chance ⌊X⌋₊ (fits B A r) ≤ a + margin ⌊X⌋₊ at hb
    constructor
    · rw [← sub_sub]
      exact (sub_le_sub hb.1 le_rfl).trans (round_lower hx hk le_rfl
        (Nat.le_succ _) (fun _ ↦ id))
    · apply ciSup_le
      intro A
      rw [← add_assoc]
      exact (round_upper hx hk _).trans (add_le_add (hb.2 A.val) le_rfl)
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u (bounds.mono fun _ e ↦ e.1)
      (bounds.mono fun X e ↦ (opt_lower B r X).trans e.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
      (bounds.mono fun X e ↦ e.1.trans (opt_lower B r X)) (bounds.mono fun _ e ↦ e.2)

theorem sampled_limit : Tendsto (fun X ↦ probability X (sampled (table correction) X))
    atTop (𝓝 1) := by
  have hh : Tendsto (fun X : ℝ ↦ ⌊X⌋₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun X ↦ Nat.le_succ _) floor_top
  have lo := ((after_limit admissible).comp hh).sub round_limit
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _
    (Eventually.of_forall fun _ ↦ prob_le _ _)
  filter_upwards [eventually_gt_atTop 0, floor_top.eventually (eventually_gt_atTop 0)]
    with X hx hk
  apply round_lower hx.le hk (Nat.le_succ _) le_rfl
  rintro n ⟨A,ha,h⟩
  refine ⟨A,ha,fun j hj ↦ h j (hj.trans ?_)⟩
  apply Nat.floor_mono
  apply Real.sqrt_le_sqrt
  apply Real.log_le_log hx
  push_cast
  exact (Nat.lt_floor_add_one X).le

end Counts
