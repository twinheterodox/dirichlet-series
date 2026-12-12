module

public import ShiftedEvenBeta.Center

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

variable {B b m : ℕ}

theorem omit_diagonal (hb : Odd b) (hle : b ≤ 2*B-1) :
    (omitRoot B (1/b)).eval (-(1/(b:ℚ))) ≠ 0 := by
  have hp := hb.pos
  have hd : b ∈ denominators B := mem_denominators.mpr ⟨hb, hle⟩
  have h1 : 1 ∈ classes b := mem_classes.mpr ⟨by omega, odd_one, Nat.coprime_one_right _⟩
  let f (d v : ℕ) : ℚ[X] := X + C ((v : ℚ)/d)
  have hz (d v : ℕ) (hd' : d ∈ denominators B) (hv : v ∈ classes d)
      (hn : v ≠ 1 ∨ d ≠ b) : (f d v).eval (-(1/(b:ℚ))) ≠ 0 := by
    have hd0 := (mem_denominators.mp hd').1.pos
    simp only [f, eval_add, eval_X, eval_C]
    intro h
    have he : (v : ℚ)/d = 1/b := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at he
    have he' : v*b = d := by exact_mod_cast he
    have hv1 := (mem_classes.mp hv).2.2.symm.eq_one_of_dvd ⟨b, he'.symm⟩
    simp [hv1] at he'
    exact hn.elim (· hv1) (· he'.symm)
  let p := (∏ v ∈ (classes b).erase 1, f b v) *
    ∏ d ∈ (denominators B).erase b, ∏ v ∈ classes d, f d v
  have hs : central B = (X + C (1/(b:ℚ))) * p := by
    change (∏ d ∈ denominators B, ∏ v ∈ classes d, f d v) = _
    rw [← mul_prod_erase _ _ hd, ← mul_prod_erase _ (f b) h1, mul_assoc]
    simp only [p, f, Nat.cast_one]
  rw [omitRoot, hs, mul_divByMonic_cancel_left _ (monic_X_add_C _)]
  simp only [p, eval_mul, eval_prod]
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun v hv ↦
      hz b v hd (mem_erase.mp hv).2 (.inl (mem_erase.mp hv).1)
  · exact prod_ne_zero_iff.mpr fun d h ↦ prod_ne_zero_iff.mpr fun v hv ↦
      hz d v (mem_erase.mp h).2 hv (.inr (mem_erase.mp h).1)

theorem omit_off_diagonal {d l : ℕ} (hb : Odd b) (hle : b ≤ 2*B-1)
    (hd : Odd d) (hdb : d ≤ b) (hl : l < d) (hn : l ≠ 0 ∨ d < b) :
    (omitRoot B (gridPoint d l)).eval (-(1/(b:ℚ))) = 0 := by
  have hp := hb.pos
  have hdp := hd.pos
  have h : (central B).eval (-(1/(b:ℚ))) = 0 := by
    rw [split_central hb hle hp]
    simp [gridPoint]
  rw [split_central hd (hdb.trans hle) hl, eval_mul, eval_add, eval_X, eval_C] at h
  refine (mul_eq_zero.mp h).resolve_left fun he ↦ ?_
  have he' : gridPoint d l = 1/b := by linarith
  rw [gridPoint, div_eq_div_iff (by positivity) (by positivity), one_mul] at he'
  have he'' : (2*l+1)*b = d := by exact_mod_cast he'
  rcases hn with hn|hn
  · nlinarith [Nat.mul_pos (Nat.pos_of_ne_zero hn) hp]
  · nlinarith

theorem kernel_diagonal (hb : Odd b) (hle : b ≤ 2*B-1) (hm : 0 < m) :
    (kernelPoly B m b).eval (-(1/(b:ℚ))) ≠ 0 := by
  simp only [kernelPoly, eval_finsetSum, eval_mul, eval_C, eval_pow]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hb.pos)]
  · simpa [gridPoint] using pow_ne_zero m (omit_diagonal hb hle)
  · intro l hl hn
    rw [omit_off_diagonal hb hle hb le_rfl (mem_range.mp hl) (.inl hn),
      zero_pow hm.ne', mul_zero]

theorem kernel_triangular {d : ℕ} (hb : Odd b) (hle : b ≤ 2*B-1) (hd : Odd d)
    (hdb : d < b) (hm : 0 < m) : (kernelPoly B m d).eval (-(1/(b:ℚ))) = 0 := by
  simp only [kernelPoly, eval_finsetSum, eval_mul, eval_C, eval_pow]
  refine sum_eq_zero fun l hl ↦ ?_
  rw [omit_off_diagonal hb hle hd hdb.le (mem_range.mp hl) (.inr hdb), zero_pow hm.ne', mul_zero]

/-- Evaluating at the distinguished pole of the largest index occurring
in a relation isolates that index after clearing the common denominator. -/
theorem linearIndependent_of_triangular_eval {n : ℕ} (P : Fin n → Polynomial ℚ)
    (z : Fin n → ℚ) (hdiag : ∀ i, (P i).eval (z i) ≠ 0)
    (htri : ∀ i j, i < j → (P i).eval (z j) = 0) : LinearIndependent ℚ P := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let J := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := J.max' hJ
  have hj := Finset.max'_mem J hJ
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hz := congrArg (evalRingHom (z j)) hc
  simp only [map_sum, coe_evalRingHom, eval_smul, smul_eq_mul, eval_zero] at hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hz
  · exact (mul_ne_zero hjc (hdiag j)) hz
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [htri l j h, mul_zero]
    · have hl : c l = 0 := by
        by_contra hn
        have hmem : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        exact (not_lt_of_ge (Finset.le_max' J l hmem)) h
      rw [hl, zero_mul]

theorem independent_kernels (k : ℕ) (hm : 0 < m) :
    LinearIndependent ℚ (fun i : Fin (k+1) ↦ kernelPoly (k+1) m (oddBase i)) := by
  refine linearIndependent_of_triangular_eval _ (fun i ↦ -(1/(oddBase i : ℚ)))
    (fun i ↦ kernel_diagonal (oddBase_odd i) (oddBase_le i) hm) ?_
  intro i j hij
  exact kernel_triangular (oddBase_odd j) (oddBase_le j) (oddBase_odd i)
    (by unfold oddBase; omega) hm

end
end ShiftedEvenBeta
