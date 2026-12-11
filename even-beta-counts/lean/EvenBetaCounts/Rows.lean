module

public import EvenBetaCounts.Reflection
public import EvenBetaCounts.LocalCoefficients
public import EvenBetaCounts.BetaExpansion
public import EvenBetaCounts.SummedDecay

@[expose] public section

namespace EvenBetaCounts

open Polynomial Finset

abbrev Pole (n : ℕ) := Fin (n+1)

def polePoint {n : ℕ} (i : Pole n) : ℚ := -4 * (i.val : ℚ)

theorem polePoint_injective (n : ℕ) : Function.Injective (polePoint (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℚ)
  dsimp [polePoint] at h
  linarith

noncomputable def weightedNumerator (B r S n : ℕ) (W : Polynomial ℚ) : Polynomial ℚ :=
  C (normalization B r S n) * W * numerator B r n

/-- Uncancelled denominator of order `S`. Its highest pole coefficient is zero. -/
def IsPoleExpansion (B r S n : ℕ) (W : Polynomial ℚ) (c : Pole n → Fin S → ℚ) : Prop :=
  weightedNumerator B r S n W = ∑ i, otherPoleFactors polePoint S i *
    ∑ j, c i j • (X - C (polePoint i)) ^ (j : ℕ)

theorem exists_poleExpansion {B r S n E : ℕ} (hB : 0 < B)
    (hdeg : (2*r+4)*totientSum B ≤ S) (hE : E+1 < S)
    (W : Polynomial ℚ) (hw : W.natDegree ≤ E) : ∃ c, IsPoleExpansion B r S n W c := by
  apply exists_partial_fraction_numerators _ (polePoint_injective n)
  apply lt_of_le_of_lt degree_le_natDegree
  apply WithBot.coe_lt_coe.mpr
  have H := natDegree_mul_le (p := C (normalization B r S n) * W) (q := numerator B r n)
  have hW := (natDegree_C_mul_le (normalization B r S n) W).trans hw
  rw [numerator_natDegree hB] at H
  have hel : totientSum B * (2*r+4) ≤ S := by simpa only [Nat.mul_comm] using hdeg
  have hmul := Nat.mul_le_mul_right n hel
  change (C (normalization B r S n) * W * numerator B r n).natDegree < (n+1)*S
  rw [Nat.add_mul, one_mul]
  nlinarith only [H,hW,hmul,hE]

theorem poleExpansion_unique {B r S n : ℕ} {W : Polynomial ℚ} {c d : Pole n → Fin S → ℚ}
    (hc : IsPoleExpansion B r S n W c) (hd : IsPoleExpansion B r S n W d) : c = d := by
  funext i j
  obtain ⟨u, hu, hcj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  obtain ⟨v, hv, hdj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hd i
  have huv : u = v := Units.ext (hu.symm.trans hv)
  subst v
  exact (hcj j).symm.trans (hdj j)

theorem denominator_eq_pole_product (S n : ℕ) :
    denominator S n = ∏ i : Pole n, poleFactor polePoint S i := by
  change _ = ∏ i : Pole n, (X - C (-4 * (i.val : ℚ))) ^ S
  rw [Fin.prod_univ_eq_prod_range (fun h : ℕ ↦ (X - C (-4 * (h : ℚ))) ^ S)]
  unfold denominator
  apply prod_congr rfl
  intro i _
  rw [neg_mul, C_neg, sub_neg_eq_add]

/-- Evaluate the expansion away from the poles, over any characteristic-zero field. -/
theorem poleExpansion_eval {B r S n : ℕ} {W : Polynomial ℚ} {c : Pole n → Fin S → ℚ}
    (hc : IsPoleExpansion B r S n W c) {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : Pole n, t - (polePoint i : K) ≠ 0) :
    (normalization B r S n : K) * W.eval₂ (Rat.castHom K) t *
        (numerator B r n).eval₂ (Rat.castHom K) t / (denominator S n).eval₂ (Rat.castHom K) t =
      ∑ i, ∑ j, (c i j : K) / (t - (polePoint i : K)) ^ (S - (j : ℕ)) := by
  classical
  let g := eval₂RingHom (Rat.castHom K) t
  let l (i : Pole n) := t - (polePoint i : K)
  let P := weightedNumerator B r S n W
  let Q := denominator S n
  have hg (p : Polynomial ℚ) : g p = p.eval₂ (Rat.castHom K) t := rfl
  have hC (a : ℚ) : g (C a) = (a : K) := by rw [hg, eval₂_C]; rfl
  have hX (i : Pole n) : g (X - C (polePoint i)) = l i := by
    rw [map_sub, hC, hg, eval₂_X]
  have hQ : g Q = ∏ i : Pole n, l i ^ S := by
    dsimp only [Q]
    rw [denominator_eq_pole_product, map_prod]
    simp only [poleFactor, map_pow, hX]
  have hQne : g Q ≠ 0 := by rw [hQ]; exact prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (ht i))
  change (normalization B r S n : K) * g W * g (numerator B r n) / g Q = _
  rw [show (normalization B r S n : K) * g W * g (numerator B r n) = g P by simp [P, weightedNumerator, hC]]
  apply (div_eq_iff hQne).mpr
  change P = _ at hc
  rw [hc, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  have hprod : g (otherPoleFactors polePoint S i) = ∏ k ∈ (univ : Finset (Pole n)).erase i, l k ^ S := by
    simp only [otherPoleFactors, poleFactor, map_prod, map_pow, hX]
  have he : g Q = g (otherPoleFactors polePoint S i) * l i ^ S := by
    rw [hQ,hprod,prod_erase_mul _ _ (mem_univ i)]
  rw [smul_eq_C_mul, map_mul, hC, map_pow, hX, he]
  have hlj : l i ^ S = l i ^ (S-(j : ℕ)) * l i ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  rw [hlj]
  field_simp [ht i]
  ring

/-- The numerator vanishes at each pole, eliminating the highest order. -/
theorem poleExpansion_top_zero {B r S n : ℕ} (hB : 0 < B) {W : Polynomial ℚ}
    {c : Pole n → Fin S → ℚ} (hc : IsPoleExpansion B r S n W c) (i : Pole n) (j : Fin S)
    (hj : (j : ℕ) = 0) : c i j = 0 := by
  obtain ⟨u, _, ht⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  rw [← ht j, hj, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  have hzero : (weightedNumerator B r S n W).eval (polePoint i) = 0 := by
    obtain ⟨f, hf⟩ := pole_product_dvd_numerator hB r n
    simp only [weightedNumerator, hf, eval_mul, eval_prod]
    have hz : (∏ h ∈ range (n+1), eval (polePoint i) (X + C (4 * (h : ℚ)))) = 0 := by
      refine prod_eq_zero (i := i.val) (mem_range.mpr i.isLt) ?_
      simp only [eval_add, eval_X, eval_C, polePoint]
      ring
    rw [hz,zero_mul,mul_zero]
  have hC : PowerSeries.constantCoeff (↑(taylor (polePoint i) (weightedNumerator B r S n W)) : PowerSeries ℚ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_zero_eq_eval_zero, taylor_eval, zero_add]
    exact hzero
  rw [hC, zero_mul]

end EvenBetaCounts
