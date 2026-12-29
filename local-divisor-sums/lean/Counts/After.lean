module
public import Counts.Scale
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real Filter Topology

theorem chance_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ chance X P := by
  unfold chance; positivity

theorem chance_le_one (X : ℕ) (P : ℕ → Prop) : chance X P ≤ 1 := by
  rw [chance_mass]
  apply (div_le_div_of_nonneg_right (mass_le _ _) (by positivity : 0 ≤ (X:ℝ))).trans
  rw [Nat.card_Ioc, show 2 * X - X = X by omega]
  exact div_self_le_one _

theorem chance_mono {X : ℕ} {P Q : ℕ → Prop} (h : ∀ n ∈ Ioc X (2*X), P n → Q n) :
    chance X P ≤ chance X Q :=
  div_le_div_of_nonneg_right (mass_mono h) (by positivity)

theorem chance_not {X : ℕ} (hx : 0 < X) (P : ℕ → Prop) :
    chance X (fun n ↦ ¬P n) = 1 - chance X P := by
  have he : mass (Ioc X (2*X)) (fun n ↦ ¬P n) + mass (Ioc X (2*X)) P = X := by
    rw [mass_sum, mass_sum, ← sum_add_distrib]
    trans ∑ _ ∈ Ioc X (2*X), (1:ℝ)
    · exact sum_congr rfl fun n _ ↦ by by_cases h : P n <;> simp [h]
    · simp [show 2*X-X = X by omega]
  rw [eq_sub_iff_add_eq, chance_mass, chance_mass, ← add_div, he, div_self (by positivity)]

private def upper (t : ℝ) := (240 * log 4) * ((1 + 4 * log t) / t)

private theorem upper_limit : Tendsto upper atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  unfold upper
  simpa only [ add_div, mul_div_assoc, mul_zero, add_zero] using
    (h1.add (h2.const_mul 4)).const_mul (240 * log 4)

private theorem upper_bound {X : ℕ} (hx : 3 ≤ X) (ht : 1 ≤ scale X)
    (hw : width X ≤ X) (hw' : (width X ^ 2)^2 ≤ X) :
    chance X (fun n ↦ ¬good (width X) n) ≤ upper (scale X) := by
  have hx' : 0 < X := by omega
  have hp : 0 < scale X := by linarith
  have hl : 0 < log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hwid : (width X:ℝ)+1 ≤ 2*(scale X)^2 := by
    linarith [width_le X, one_le_pow₀ (n := 2) ht]
  obtain ⟨hu, hq⟩ := weights_scale hx ht
  have hu' := weight_nonneg (Icc 1 (width X ^ 2))
  have hq' := weight_nonneg (singles (3*X))
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hlu : 0 ≤ log (scale X) := log_nonneg ht
  rw [chance_mass, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hl
  apply (exception_bound hx' hw hw').trans
  calc
    _ ≤ (2*(scale X)^2) * (12 * log 4 * X * (1 + 4*log (scale X)) * (10*scale X)) := by
      gcongr
    _ = upper (scale X) * X * log X := by
      rw [← scale_fourth hx', upper]
      field_simp
      ring

theorem bad_limit : Tendsto (fun X ↦ chance X (fun n ↦ ¬good (width X) n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (upper_limit.comp scale_top) (Eventually.of_forall fun _ ↦ chance_nonneg _ _)
  filter_upwards [eventually_ge_atTop 3, scale_top.eventually (eventually_ge_atTop 1),
    width_eventually] with X hx ht hw
  exact upper_bound hx ht hw.1 hw.2

/-- The after-sampling assertion holds for every admissible correction sequence. -/
theorem after_limit {c : ℕ → ℕ} (hc : allowed c) :
    Tendsto (fun X ↦ chance X (afterDraw (table c) X)) atTop (𝓝 1) := by
  have lo := tendsto_const_nhds (x := (1:ℝ)) |>.sub bad_limit
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _
    (Eventually.of_forall fun _ ↦ chance_le_one _ _)
  filter_upwards [eventually_gt_atTop 0] with X hx
  change 1 - chance X (fun n ↦ ¬good (width X) n) ≤ _
  rw [chance_not hx, sub_sub_cancel]
  exact chance_mono fun n hn h ↦ window hc (hx.trans (mem_Ioc.mp hn).1) h

end Counts
