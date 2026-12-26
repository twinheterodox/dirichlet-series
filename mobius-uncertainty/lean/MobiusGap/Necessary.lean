module
public import MobiusGap.Strict
@[expose] public section

/-! The sharp obstruction, allowing independent upper limits. -/
noncomputable section
open Filter Real
open scoped Topology
namespace MobiusGap

def K (a : ℕ) (α : ℝ) := 6 * sin (π * α) / (π^3 * (a:ℝ)^2)

variable {a : ℕ} {f g : ℕ → ℂ} {U V α β : ℝ}

theorem sin_pos (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    0 < sin (π * α) :=
  sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right pi_pos (by linarith))

theorem K_pos (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    0 < K a α := by
  have h := sin_pos hα hβ hab
  unfold K
  positivity

theorem K_mul (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) :
    K a α * (Gamma α * Gamma β) = wt 1 a ^ 2 * (6/π^2) := by
  have h := sin_pos hα hβ hab
  rw [show β = 1-α by linarith,Gamma_mul_Gamma_one_sub,K,wt,rpow_neg_one]
  field_simp

theorem Pair.necessary (h : Pair f g) (ha : First a g)
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hf : Upper f α U) (hg : Upper g β V) :
    K a α < U * V := by
  obtain ⟨n,hn,hz⟩ := h.witness ha hα hβ hab (show 0 ≤ V+1 by linarith) (hg _ (by linarith))
  have hl : wt 1 a ^ 2 * (1 + gain 1 n) * (6/π^2) ≤ (V * Gamma α) * (U * Gamma β) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hc (x : ℝ) : Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) := by
      simpa using ht.const_add x
    apply ge_of_tendsto (((hc V).mul_const (Gamma α)).mul ((hc U).mul_const (Gamma β)))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hpos : 0 < t := ht'
    exact h.strict_row ha hn hz hα hβ hab (by linarith : 0 ≤ U+t) (by linarith : 0 ≤ V+t)
      (hf _ (by linarith)) (hg _ (by linarith))
  have hp : 0 < gain 1 n := div_pos
    (sq_pos_of_pos (wt_pos 1 (show 0 < n^2 by positivity))) (cost_pos _)
  apply lt_of_mul_lt_mul_right _ (mul_pos (Gamma_pos_of_pos hα) (Gamma_pos_of_pos hβ)).le
  rw [K_mul ha.1 hα hβ hab,show U * V * (Gamma α * Gamma β) =
    V * Gamma α * (U * Gamma β) by ring]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right (sq_pos_of_pos (wt_pos 1 ha.1)) (by linarith)) (by positivity)) hl

end MobiusGap
