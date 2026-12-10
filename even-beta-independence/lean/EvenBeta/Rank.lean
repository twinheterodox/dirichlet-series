module

public import EvenBeta.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! The linear-algebra reduction and the final comparison of orders in the
weak rank argument of Sections 6 and 7. -/

namespace EvenBeta

open Matrix

/-- Insert the even coordinates, with the factors in the evaluation identity
for `H_j(-1)`, and preserve the constant coordinate. -/
def evenEmbeddingMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d / 2 + 1)) ℚ :=
  fun i j ↦ if i = 0 then (if j = 0 then 1 else 0)
    else if i.val = 2 * j.val then -(2 : ℚ) ^ (i.val + 1) else 0

@[simp] theorem evenEmbeddingMatrix_mulVec_zero (d : ℕ) (x : Fin (d / 2 + 1) → ℚ) :
    (evenEmbeddingMatrix d *ᵥ x) 0 = x 0 := by
  classical
  simp [evenEmbeddingMatrix, Matrix.mulVec, dotProduct]

/-- Nonzero row multipliers and the elimination of the odd coordinates
preserve the weak rank condition on the constant coordinate. -/
theorem weak_rank_even_columns {ι : Type*} {d : ℕ}
    (A : Matrix ι (Fin (d + 1)) ℚ) (scale : ι → ℚ) (hscale : ∀ i, scale i ≠ 0)
    (hA : ∀ v : Fin (d + 1) → ℚ, A *ᵥ v = 0 → v 0 = 0)
    {x : Fin (d / 2 + 1) → ℚ}
    (h : ∀ i, scale i * ((A * evenEmbeddingMatrix d) *ᵥ x) i = 0) :
    x 0 = 0 := by
  have hzero : (A * evenEmbeddingMatrix d) *ᵥ x = 0 := by
    funext i
    exact (mul_eq_zero.mp (h i)).resolve_left (hscale i)
  have h' : A *ᵥ (evenEmbeddingMatrix d *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec]
    exact hzero
  simpa using hA (evenEmbeddingMatrix d *ᵥ x) h'

/-- Once the six local order contributions give the inequality in Section 6,
its left side eventually exceeds its right side under the rank condition. -/
theorem rank_count_eventually_impossible (a h : ℕ) (r κ ω C : ℝ)
    (hm : (h + 1 : ℕ) * (κ - 2 * r) + ω > a) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ b : ℕ, b ≤ a →
      ¬ (2 * (h + 1 : ℕ) * κ * n + 2 * ω * n - 2 * b * n ≤
        4 * r * n * (h + 1 : ℕ) + C) := by
  let gap := (h + 1 : ℕ) * (κ - 2 * r) + ω - (a : ℝ)
  have hgap : 0 < gap := sub_pos.mpr hm
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (2 * gap))
  refine ⟨N, ?_⟩
  intro n hn b hb hcount
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (b : ℝ) ≤ a := by exact_mod_cast hb
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hg : C < (2 * gap) * n := by
    rw [mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * gap)).mp
    exact hN.trans_le hn'
  have hba := mul_le_mul_of_nonneg_right hb' hnnonneg
  dsimp [gap] at hg
  linarith only [hg, hcount, hba]

end EvenBeta
