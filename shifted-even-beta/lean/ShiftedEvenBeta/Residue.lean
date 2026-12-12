module

public import ShiftedEvenBeta.Center

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

variable {B m b a : ℕ} {W : ℚ[X]} {c d : Pole 1 → Fin a → ℚ}

def gramNumerator (B m a b : ℕ) (W : ℚ[X]) : ℚ[X] :=
  C (normalization B m a 1) * W * kernelPoly B m b * outer B ^ m

theorem gram_degree (hdeg : 5 * (m * oddTotientSum B) < a)
    (hw : W.natDegree ≤ weightDegree B m) (b : ℕ) :
    (gramNumerator B m a b W).natDegree < a * (1+1) := by
  have h₁ := (natDegree_C_mul_le (normalization B m a 1) W).trans hw
  have h₂ := (natDegree_mul_le).trans (Nat.add_le_add h₁ (kernel_degree B m b))
  have h₃ : (outer B ^ m).natDegree ≤ 5*(m*oddTotientSum B) := by
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left m (outer_degree B)).trans (by ring_nf; exact le_rfl)
  have h₄ : weightDegree B m ≤ m * oddTotientSum B := Nat.mul_le_mul_left m (Nat.sub_le _ _)
  exact (natDegree_mul_le.trans (Nat.add_le_add h₂ h₃)).trans_lt (by omega)

theorem mirror_gram (hB : 0 < B) (hb : Odd b) (hle : b ≤ 2*B-1)
    (hw : mirror W = W) (m a : ℕ) :
    mirror (gramNumerator B m a b W) = gramNumerator B m a b W := by
  simp only [gramNumerator, map_mul, map_pow, mirror_C, hw, mirror_kernel hb hle, mirror_outer hB]

def topIndex {a : ℕ} (ha : 0 < a) : Fin a := ⟨a-1, by omega⟩

theorem row_at_one (m b : ℕ) (c : Pole 1 → Fin a → ℚ) :
    rowConstant m b c = ∑ l ∈ range b, (-1:ℚ)^l *
      ∑ j, derived m c 1 j / (gridPoint b l)^order m j := by
  rw [rowConstant_groups, Fin.sum_univ_two]
  simp

theorem residue_term (hB : 0 < B) (hm : Odd m) (hw : mirror W = W)
    (hc : IsPoleExpansion B m a 1 W c) (x : ℚ) (j : Fin a) :
    c 0 j * PowerSeries.coeff (a-1-j.val) (inverseBlock x m) =
      derived m c 1 j / x^order m j := by
  have hw' (t : ℚ) : W.eval (-2*((1 : ℕ):ℚ)-t) = W.eval t := by
    rw [Nat.cast_one, mul_one, ← eval_mirror, hw]
  have hr : c 1 j = -((-1:ℚ)^(a-j.val) * c 0 j) := poleExpansion_reflect hB hm odd_one hw' hc 0 j
  have hp := hm.pos
  have he : order m j = m+(a-1-j.val) := by unfold order; omega
  rw [derived, he, hr, inverseBlock, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hp,
    PowerSeries.coeff_mk, show m + (a-1-j.val) - 1 = m - 1 + (a-1-j.val) by omega,
    show a-j.val = (a-1-j.val)+1 by omega, pow_succ, neg_pow, inv_pow, pow_add x,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem residue_convolution (hB : 0 < B) (hm : Odd m) (hw : mirror W = W)
    (hc : IsPoleExpansion B m a 1 W c) (ha : 0 < a)
    (s : PowerSeries ℚ) (hs : ∀ j : Fin a, PowerSeries.coeff j.val s = c 0 j) (x : ℚ) :
    PowerSeries.coeff (a-1) (s * inverseBlock x m) =
      ∑ j, derived m c 1 j / x^order m j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i s * PowerSeries.coeff j (inverseBlock x m)),
    show (a-1).succ = a by omega, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hs j, residue_term hB hm hw hc]

theorem gram_series (hb : Odd b) (hle : b ≤ 2*B-1) (hm : 0 < m)
    (a : ℕ) (W : ℚ[X]) (s : PowerSeries ℚ) :
    atPoint 0 (gramNumerator B m a b W) * s =
      ∑ l ∈ range b, PowerSeries.C ((-1:ℚ)^l) *
        (atPoint 0 (weightedNumerator B m a 1 W) * s * inverseBlock (gridPoint b l) m) := by
  simp only [gramNumerator, kernelPoly, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  let x := gridPoint b l
  have hx : x ≠ 0 := by have := hb.pos; dsimp [x, gridPoint]; positivity
  have ht : atPoint 0 (X + C x) = PowerSeries.X + PowerSeries.C x := by
    simpa using atPoint_linear 0 (-x)
  let p := C (normalization B m a 1) * W * omitRoot B x ^ m * outer B ^ m
  have hp : weightedNumerator B m a 1 W = p * (X + C x)^m := by
    rw [weightedNumerator, split_numerator, split_central hb hle (mem_range.mp hl), mul_pow, mul_pow]
    dsimp only [p, x]
    ac_rfl
  have hs : atPoint 0 (weightedNumerator B m a 1 W) * s * inverseBlock x m = atPoint 0 p * s := by
    rw [hp, map_mul, map_pow (atPoint 0), ht, mul_right_comm _ _ s, mul_assoc,
      mul_comm _ (inverseBlock x m), inverseBlock_mul hx hm, mul_one]
  rw [hs, ← atPoint_C 0, ← mul_assoc (atPoint 0 (C _)), ← map_mul]
  congr 2
  dsimp only [p, x]
  ac_rfl

/-- The simple-pole coefficient after division by the grid powers is the
row constant of the differentiated expansion, including the alternating sign. -/
theorem gram_residue (hB : 0 < B) (hm : Odd m) (hb : Odd b) (hle : b ≤ 2*B-1)
    (ha : 0 < a) (hw : mirror W = W) (hc : IsPoleExpansion B m a 1 W c)
    (hd : Expands (gramNumerator B m a b W) d) :
    d 0 (topIndex ha) = rowConstant m b c := by
  obtain ⟨u, hu, hf⟩ := local_coeff_of_partial_fractions _ (polePoint_injective 1) _ _ hc 0
  obtain ⟨v, hv, hg⟩ := local_coeff_of_partial_fractions _ (polePoint_injective 1) _ _ hd 0
  have huv : u = v := Units.ext (hu.symm.trans hv)
  subst v
  let s := (atPoint 0 (otherPoleFactors polePoint a (0 : Pole 1))).invOfUnit u
  have hz : polePoint (0 : Pole 1) = 0 := by simp [polePoint]
  rw [← hg, hz, row_at_one]
  simp only [hz] at hf
  change PowerSeries.coeff (a-1) (atPoint 0 (gramNumerator B m a b W) * s) = _
  rw [gram_series hb hle hm.pos, map_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_C_mul]
  exact congrArg _ (residue_convolution hB hm hw hc ha (atPoint 0 (weightedNumerator B m a 1 W) * s) hf _)

end
end ShiftedEvenBeta
