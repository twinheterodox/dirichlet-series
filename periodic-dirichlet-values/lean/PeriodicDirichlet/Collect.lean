module

public import PeriodicDirichlet.Discrepancy
public import PeriodicDirichlet.Forms
public import AsymptoticBeta.Collect

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset Filter
open scoped Topology
variable {D s q n δ : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ}

omit [NeZero D] in
theorem samples (H : Family Q U f) (hq : q ∈ Q) (g : ℚ → ℝ) :
    (∑ t ∈ fractions U, rowValue f q t * g t) + (f 0:ℝ) * g 1 =
      ∑ j ∈ range q, (f (j+1):ℝ) * g (sample q j) := by
  have hp := H.positive q hq
  have hx : sample q (q-1) = 1 := by
    rw [sample,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,div_self (by positivity)]
  have hf : f (↑(q-1:ℕ) + 1) = f 0 := by
    rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,H.cast_zero hq]
  conv_rhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ q from hp)]
  rw [sum_range_succ,hx,hf]
  congr 1
  simp only [rowValue,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  by_cases ht : f (j+1) = 0
  · simp [ht]
  have hm : sample q j ∈ fractions U := by
    simpa [sample] using H.cover q hq (j+1) (by omega) (by omega) (by simpa using ht)
  rw [sum_eq_single_of_mem _ hm]
  · simp
  intro t _ h
  rw [ite_eq_right (Ne.symm h),zero_mul]

omit [NeZero D] in
theorem row_prefix (H : Family Q U f) (hq : q ∈ Q) (c : Table n s) (N : ℕ) :
    (∑ t ∈ fractions U, rowValue f q t * (∑ l ∈ range N, (value c (l+t):ℝ))) +
      (f 0:ℝ) * ∑ l ∈ range N, (value c (l+1):ℝ) =
      ∑ j ∈ range (N*q), entry f q c j := by
  rw [samples H hq (fun t ↦ ∑ l ∈ range N, (value c (l+t):ℝ))]
  simp only [mul_sum]
  rw [sum_comm,← batches]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [entry,sample_shift (H.positive _ hq),H.shift hq]

def gridPrefix (U : Finset ℕ) (W : Coeffs Q f δ s) (c : Table n s) (N : ℕ) : ℝ :=
  ∑ t : ↥(fractions U), ∑ l ∈ range N, aggregate W t.val * (value c (l+t.val):ℝ)

theorem collect (H : Family Q U f) (W : Coeffs Q f δ s) (c : Table n s)
    (hz : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    Tendsto (gridPrefix U W c) atTop (𝓝 (∑ i, (W.w i:ℝ) * linearForm f (W.x i) c)) := by
  have ht (i : Fin (W.k+1)) : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ range (N*W.x i), entry f (W.x i) c j) atTop
      (𝓝 (linearForm f (W.x i) c)) := by
    have h : Tendsto (fun N : ℕ ↦ N*W.x i) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_right N (H.positive _ (W.mem i))) tendsto_id
    exact (form_limit H (W.mem i) c hz).comp h
  refine (tendsto_finsetSum univ fun i _ ↦ (ht i).const_mul (W.w i:ℝ)).congr'
    (Eventually.of_forall fun N ↦ ?_)
  have hw : (∑ i, (W.w i:ℝ)) = 0 := by exact_mod_cast W.zero
  simp only [← row_prefix H (W.mem _),mul_add,sum_add_distrib]
  rw [← sum_mul,hw,zero_mul,add_zero]
  unfold gridPrefix
  simp only [← mul_sum]
  rw [show (∑ t : ↥(fractions U), aggregate W t.val * ∑ l ∈ range N, (value c (l+t.val):ℝ)) =
      ∑ t ∈ fractions U, aggregate W t * ∑ l ∈ range N, (value c (l+t):ℝ) from
        sum_attach (fractions U) (fun t ↦ aggregate W t * ∑ l ∈ range N, (value c (l+t):ℝ))]
  simp only [aggregate,sum_mul,mul_assoc]
  rw [sum_comm (s := fractions U)]
  exact sum_congr rfl fun i _ ↦ mul_sum _ _ _

end PeriodicDirichlet
