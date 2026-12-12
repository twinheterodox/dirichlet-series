module

public import AsymptoticBeta.Transform
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section
noncomputable section
namespace AsymptoticBeta

open Filter Polynomial
open scoped Topology
variable {ι : Type*} {x w : ι → ℝ} {Q : ℝ[X]} {N : ℕ}

/-- The atoms lie on a lattice of positive spacing. -/
def Separated (x : ι → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |x i - x j|

theorem Separated.offset (hx : Separated x) (j : ι) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, u ≤ |x j + u - x i| := by
  obtain ⟨δ,hδ,hd⟩ := hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < δ / 2 by positivity))] with u hu ht
  change 0 < u at hu
  change u < δ / 2 at ht
  intro i
  by_cases h : j = i
  · rw [h, add_sub_cancel_left, abs_of_pos hu]
  have ha := abs_sub_le (x j) (x j + u) (x i)
  rw [show x j - (x j + u) = -u by ring, abs_neg, abs_of_pos hu] at ha
  linarith [hd j i h]

theorem Orthogonal.mass_sum (ho : Orthogonal w x Q N) (hN : 0 < N) :
    Summable (fun i ↦ w i * Q.eval (x i)) := by
  simpa only [eval_one, mul_one] using (ho 1 (by simpa using hN)).summable

theorem off_grid (hx : Separated x) (hs : Summable fun i ↦ w i * Q.eval (x i)) (j : ι) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (∀ i, x j + u ≠ x i) ∧
      Summable (fun i ↦ w i * Q.eval (x i) / (x j + u - x i)) := by
  filter_upwards [self_mem_nhdsWithin, hx.offset j] with u hu hh
  change 0 < u at hu
  refine ⟨fun i ↦ sub_ne_zero.mp (abs_pos.mp (hu.trans_le (hh i))), ?_⟩
  have hn : Summable fun i ↦ ‖w i * Q.eval (x i)‖ := hs.abs
  refine Summable.of_norm_bounded (hn.div_const u) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hu (hh i)

/-- Recover a single atom by approaching it from the right. -/
theorem cauchy_residue (hx : Separated x) (hs : Summable fun i ↦ w i * Q.eval (x i)) (j : ι) :
    Tendsto (fun u ↦ u * Cauchy w x Q (x j + u)) (𝓝[>] (0:ℝ))
      (𝓝 (w j * Q.eval (x j))) := by
  classical
  let f (u : ℝ) (i : ι) := u * (w i * Q.eval (x i) / (x j + u - x i))
  let g (i : ι) := if j = i then w j * Q.eval (x j) else 0
  have ht (i : ι) : Tendsto (fun u ↦ f u i) (𝓝[>] (0:ℝ)) (𝓝 (g i)) := by
    by_cases h : j = i
    · subst i
      unfold g
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      unfold f
      rw [add_sub_cancel_left]
      field_simp
    obtain ⟨δ,hδ,hd⟩ := hx
    have hn := (abs_pos.mp (hδ.trans_le (hd j i h)))
    have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have t : Tendsto (fun u : ℝ ↦ x j + u - x i) (𝓝[>] 0) (𝓝 (x j - x i)) := by
      simpa using (hi.const_add (x j)).sub_const (x i)
    have ht' := hi.mul ((tendsto_const_nhds (x := w i * Q.eval (x i))).div t hn)
    simpa [f,g,h] using ht'
  have hb : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, ‖f u i‖ ≤ ‖w i * Q.eval (x i)‖ := by
    filter_upwards [self_mem_nhdsWithin,hx.offset j] with u hu hh
    change 0 < u at hu
    intro i
    unfold f
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hu,
      ← mul_div_assoc,
      div_le_iff₀ (hu.trans_le (hh i)),mul_comm]
    exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _)
  have hn : Summable fun i ↦ ‖w i * Q.eval (x i)‖ := hs.abs
  have hlim := tendsto_tsum_of_dominated_convergence hn ht hb
  simpa [f,g,Cauchy,tsum_mul_left] using hlim

end AsymptoticBeta
