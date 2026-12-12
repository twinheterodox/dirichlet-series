module

public import AsymptoticBeta.Kernel

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Filter Finset Polynomial

variable {T : Finset ℚ} {s k : ℕ} {c : ℝ}

theorem kernel_tails (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T) :
    TailRecurrence T k (kernel T s k c) (leftRec T s k) (rightRec T s k) where
  step i := kernel_step T s k c _ (block_atom hT i k _) (by
    rw [← atom_next]
    exact block_atom hT _ _ _)
  enter i hi := by
    simp only [leftRec, eval_mul,eval_prod,eval_add,eval_X,eval_C]
    apply mul_eq_zero_of_right
    refine prod_eq_zero (hR _ i.1.property) ?_
    have h : (i.2:ℝ) + 1 = k := by exact_mod_cast hi
    unfold atom
    push_cast
    linarith
  leave i hi := by
    simp only [rightRec, eval_mul,eval_prod,eval_add,eval_X,eval_C]
    apply mul_eq_zero_of_right
    refine prod_eq_zero (hR _ i.1.property) ?_
    have h : (i.2:ℝ) + 1 = -(k:ℝ) := by exact_mod_cast hi
    unfold atom
    push_cast
    linarith

theorem block_cofinite (n : ℕ) (u : ℝ) :
    ∀ᶠ z in cofinite, block n (z+u) ≠ 0 := by
  have h : ∀ᶠ z in cofinite, ∀ i ∈ range n, z ≠ -u - (i:ℝ) :=
    (eventually_all_finset _).mpr fun i _ ↦ eventually_cofinite_ne _
  filter_upwards [h] with z hz
  apply prod_ne_zero_iff.mpr
  intro i hi he
  exact hz i hi (by linarith)

theorem kernel_regular (T : Finset ℚ) (s k : ℕ) (c : ℝ) :
    ∀ᶠ z in cofinite, ContinuousAt (kernel T s k c) z := by
  filter_upwards [block_cofinite (2*k+1) (-(k:ℝ))] with z hz
  rw [← sub_eq_add_neg] at hz
  unfold kernel
  apply ContinuousAt.div
  · unfold numerator block
    fun_prop
  · unfold block
    fun_prop
  · exact pow_ne_zero _ hz

theorem kernel_companion (hc : c ≠ 0) :
    Companion (leftRec T s k) (rightRec T s k) (kernel T s k c) := by
  have h : ∀ᶠ z in cofinite, ∀ t ∈ T, block (2*k) (z + (-(k:ℝ)+t)) ≠ 0 :=
    (eventually_all_finset _).mpr fun t _ ↦ block_cofinite _ _
  have h' : ∀ᶠ z in cofinite, ∀ t ∈ T, z ≠ -((t:ℝ)-k) :=
    (eventually_all_finset _).mpr fun t _ ↦ eventually_cofinite_ne _
  filter_upwards [block_cofinite (2*k+1) (-(k:ℝ)), block_cofinite (2*k+1) (1-(k:ℝ)),
    eventually_cofinite_ne (-((k:ℝ)+1)),h,h'] with z hz hz' h₁ h₂ h₃
  rw [← sub_eq_add_neg] at hz
  rw [← add_sub_assoc] at hz'
  refine ⟨?_,?_,kernel_step _ _ _ _ _ hz hz'⟩
  · simp only [leftRec,eval_mul,eval_pow,eval_add,eval_X,eval_C,eval_prod]
    exact mul_ne_zero (pow_ne_zero _ (by intro e; apply h₁;linarith))
      (prod_ne_zero_iff.mpr fun t ht ↦ by intro e; apply h₃ t ht;linarith)
  · refine div_ne_zero (mul_ne_zero hc (prod_ne_zero_iff.mpr fun t ht ↦ ?_)) (pow_ne_zero _ hz)
    simpa [sub_eq_add_neg,add_assoc] using h₂ t ht

theorem left_degree (T : Finset ℚ) (s k : ℕ) :
    (leftRec T s k).natDegree ≤ s + T.card := by
  unfold leftRec
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_prod_le _ _ |>.trans ?_))
  · rw [natDegree_pow, natDegree_X_add_C, mul_one]
  · simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, le_refl]

theorem right_degree (T : Finset ℚ) (s k : ℕ) :
    (rightRec T s k).natDegree ≤ s + T.card := by
  unfold rightRec
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_prod_le _ _ |>.trans ?_))
  · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  · simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, le_refl]

/-- The signed grid supplies a nonzero Hankel determinant. -/
theorem kernel_nonzero (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hc : c ≠ 0) (hk : 0 < k) {v : ↥T → ℝ} {t : ↥T} (hv : v t ≠ 0)
    {M : ℕ} (hm : 0 < M)
    (hs : Moments (tailMass k v (kernel T s k c)) atom (M+s+T.card+M)) :
    ∃ m ∈ Icc M (M+s+T.card),
      (hankel (moment (tailMass k v (kernel T s k c)) atom) m).det ≠ 0 := by
  have h := kernel_tails (k := k) (s := s) (c := c) hT hR
  apply (h.shift hk v).nonzero (kernel_companion hc) (atom_separated hT)
    (kernel_regular _ _ _ _) (h.mismatch hk (kernel_companion hc) hv) hm (by omega)
    _ _ hs
  · have := left_degree T s k
    omega
  · have := right_degree T s k
    omega

end AsymptoticBeta
