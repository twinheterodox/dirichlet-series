module

public import AsymptoticBeta.Signs

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Filter
open scoped Topology
variable {s n q : ℕ} {Q : Finset ℕ}

theorem batches (m N : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ range N, ∑ j ∈ range m, f (v*m+j) = ∑ i ∈ range (N*m), f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

theorem batch_term (hp : 0 < q) (hd : 4 ∣ q) (c : Table n s) (l j : ℕ) :
    (-1:ℝ)^j * (value c (l+point q j):ℝ) = gridTerm q c (l*(q/2)+j) := by
  rw [gridTerm,point_shift hp hd,pow_add,mul_comm l (q/2),pow_mul,
    (half_even hd).neg_one_pow,one_pow,one_mul]

theorem row_partial (hQ : good Q) (hcl : ClosedGrid Q) (hq : q ∈ Q) (c : Table n s) (N : ℕ) :
    ∑ t ∈ fractions Q, signAt q t * (∑ l ∈ range N, (value c (l+t):ℝ)) =
      ∑ j ∈ range (N*(q/2)), gridTerm q c j := by
  rw [sign_sum hQ hcl hq (fun t ↦ ∑ l ∈ range N, (value c (l+t):ℝ))]
  obtain ⟨hp,hd⟩ := hQ _ hq
  simp only [mul_sum,batch_term hp hd]
  rw [sum_comm,batches]

def partialGrid (W : Weights Q s) (c : Table n s) (N : ℕ) : ℝ :=
  ∑ t : ↥(fractions Q), ∑ l ∈ range N, massesAt W t * (value c (l+t.val):ℝ)

theorem collect_grid (hQ : good Q) (hcl : ClosedGrid Q) (W : Weights Q s)
    (c : Table n s) : Tendsto (partialGrid W c) atTop
      (𝓝 (∑ i, (W.w i:ℝ) * rowForm (W.x i) c)) := by
  have ht (i : Fin (W.k+1)) : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ range (N*(W.x i/2)), gridTerm (W.x i) c j) atTop
      (𝓝 (rowForm (W.x i) c)) := by
    obtain ⟨hp,hd⟩ := hQ _ (W.mem i)
    have h : Tendsto (fun N : ℕ ↦ N*(W.x i/2)) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_right N (by omega)) tendsto_id
    exact (tendsto_expansion hp hd c).comp h
  refine (tendsto_finsetSum univ fun i _ ↦ (ht i).const_mul (W.w i:ℝ)).congr'
    (Eventually.of_forall fun N ↦ ?_)
  unfold partialGrid massesAt
  simp only [← mul_sum]
  rw [show (∑ t : ↥(fractions Q), combined W t.val * ∑ l ∈ range N, (value c (l+t.val):ℝ)) =
      ∑ t ∈ fractions Q, combined W t * ∑ l ∈ range N, (value c (l+t):ℝ) from
        sum_attach (fractions Q) (fun t ↦ combined W t * ∑ l ∈ range N, (value c (l+t):ℝ))]
  simp only [combined,sum_mul,mul_assoc]
  rw [sum_comm (s := fractions Q)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum,row_partial hQ hcl (W.mem i)]

end AsymptoticBeta
