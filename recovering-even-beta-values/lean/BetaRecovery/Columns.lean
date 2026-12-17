module

public import BetaRecovery.Evaluation

@[expose] public section
noncomputable section
namespace BetaRecovery

open Matrix Polynomial Finset

def shiftedRow (P : ℚ[X]) (d i k : ℕ) : ℚ :=
  if k ∈ Set.Icc i (i+d) then P.coeff (k-i) else 0

theorem shifted_sum (P : ℚ[X]) {d : ℕ} (hd : P.natDegree = d)
    (h i N : ℕ) (bound : i + d < N) :
    (∑ k ∈ range N, (shiftedRow P d i k : ℝ) * V (h+k)) = row P (h+i) := by
  unfold row
  rw [hd]
  symm
  let f := fun k => (shiftedRow P d i k : ℝ) * V (h+k)
  calc
    _ = ∑ j ∈ range (d+1), f (j+i) := by
      apply sum_congr rfl
      intro j hj
      have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
      have hm : j+i ∈ Set.Icc i (i+d) := by simp only [Set.mem_Icc]; omega
      simp only [f, shiftedRow, ite_eq_left hm, Nat.add_sub_cancel]
      rw [add_assoc, Nat.add_comm i j]
    _ = ∑ k ∈ (range (d+1)).image (· + i), f k :=
      (sum_image (fun a _ b _ e => Nat.add_right_cancel e)).symm
    _ = _ := by
      apply sum_subset
      · intro k hk
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
        rw [mem_range] at hj ⊢
        omega
      · intro k _ hk
        have hm : k ∉ Set.Icc i (i+d) := by
          intro e
          exact hk (mem_image.mpr ⟨k-i, mem_range.mpr (by rw [Set.mem_Icc] at e; omega),
            Nat.sub_add_cancel e.1⟩)
        simp only [f, shiftedRow, ite_eq_right hm, Rat.cast_zero, zero_mul]

theorem column (P Q R : ℚ[X]) (d e h i k : ℕ) (j : Fin (e+d))
    (hd : R.natDegree = k) (b : i+k < e+d)
    (eq : ∀ l, rows P Q d e j l = shiftedRow R k i l.val) :
    act (transform P Q d e h) (window h (e+d)) j = row R (h+i) := by
  rw [← shifted_sum R hd h i (e+d) b]
  unfold act transform mulVec dotProduct
  simp only [Matrix.map_apply, Matrix.mul_diagonal, eq, map_mul, window, V,
    mul_assoc]
  exact Fin.sum_univ_eq_sum_range (fun l => (shiftedRow R k i l : ℝ) *
    ((scale (h+l) : ℝ) * beta (2*(h+l)+2))) (e+d)

end BetaRecovery
