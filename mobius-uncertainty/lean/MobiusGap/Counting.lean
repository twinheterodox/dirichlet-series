module
public import MobiusGap.Series
@[expose] public section

/-! Positive indices only. The leading constants are measured by the normalized count. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

def supp (u : ℕ → ℂ) (x : ℝ) :=
  (Icc 1 ⌊x⌋₊).filter (fun n => u n ≠ 0)

def count (u : ℕ → ℂ) (x : ℝ) := ((supp u x).card : ℝ)

def rate (u : ℕ → ℂ) (α x : ℝ) := count u x * (log x)^α / x

def Bound (u : ℕ → ℂ) (α U : ℝ) := ∀ᶠ x in atTop, rate u α x ≤ U

def Upper (u : ℕ → ℂ) (α U : ℝ) := ∀ C : ℝ, U < C → Bound u α C

def Big (u : ℕ → ℂ) (α : ℝ) := ∃ C : ℝ, 0 < C ∧ Bound u α C

def Small (u : ℕ → ℂ) (α : ℝ) := Tendsto (rate u α) atTop (𝓝 0)

variable {u : ℕ → ℂ} {x U α : ℝ} {n : ℕ}

theorem mem_supp (hx : 0 ≤ x) : n ∈ supp u x ↔ 0 < n ∧ (n:ℝ) ≤ x ∧ u n ≠ 0 := by
  simp only [supp,mem_filter,mem_Icc,Nat.le_floor_iff hx,and_assoc,Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

theorem count_le (u : ℕ → ℂ) (hx : 0 ≤ x) : count u x ≤ x := by
  refine le_trans ?_ (Nat.floor_le hx)
  unfold count
  apply Nat.cast_le.mpr
  exact (card_filter_le _ _).trans (by simp)

theorem Bound.upper (h : Bound u α U) : Upper u α U :=
  fun _ hC => h.mono fun _ hx => hx.trans hC.le

theorem Small.upper (h : Small u α) : Upper u α 0 :=
  fun _ hC => (h.eventually (gt_mem_nhds hC)).mono fun _ hx => le_of_lt hx

theorem Bound.log_bound (h : Bound u α U) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 < y → count u (exp y) ≤ K + U * y^(-α) * exp y := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine ⟨max 0 K,le_max_left _ _,fun y hy => ?_⟩
  by_cases he : K ≤ exp y
  · apply le_add_of_nonneg_of_le (le_max_left _ _)
    have hb := hK _ he
    rw [rate,log_exp,div_le_iff₀ (exp_pos _),← le_div_iff₀ (rpow_pos_of_pos hy _)] at hb
    rwa [rpow_neg hy.le,mul_right_comm,← div_eq_mul_inv]
  · exact (count_le u (exp_pos y).le).trans <|
      ((le_of_not_ge he).trans (le_max_right _ _)).trans (le_add_of_nonneg_right (by positivity))

end MobiusGap
