module

public import ShiftedEvenBeta.Reflection
public import BetaCommon.LocalCoefficients

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon

abbrev Pole (n : ℕ) := Fin (n+1)

def polePoint {n : ℕ} (i : Pole n) : ℚ := -2 * (i.val : ℚ)

theorem polePoint_injective (n : ℕ) : Function.Injective (polePoint (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℚ)
  dsimp [polePoint] at h
  linarith

noncomputable def weightedNumerator (B m a n : ℕ) (W : Polynomial ℚ) : Polynomial ℚ :=
  C (normalization B m a n) * W * numerator B n ^ m

def Expands {a n : ℕ} (P : Polynomial ℚ) (c : Pole n → Fin a → ℚ) : Prop :=
  P = ∑ i, otherPoleFactors polePoint a i * ∑ j, c i j • (X - C (polePoint i)) ^ (j : ℕ)

/-- The expansion before differentiation, with j indexing the pole order a − j. -/
def IsPoleExpansion (B m a n : ℕ) (W : Polynomial ℚ) (c : Pole n → Fin a → ℚ) : Prop :=
  Expands (weightedNumerator B m a n W) c

def weightDegree (B m : ℕ) := m * (oddTotientSum B - 1)

theorem weightDegree_lt {B m a : ℕ} (hdeg : 5 * (m * oddTotientSum B) < a) :
    weightDegree B m < a := by
  have h : weightDegree B m ≤ m * oddTotientSum B :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

theorem exists_poleExpansion {B m a n : ℕ}
    (hdeg : 5 * (m * oddTotientSum B) < a)
    (W : Polynomial ℚ) (hw : W.natDegree ≤ weightDegree B m) :
    ∃ c, IsPoleExpansion B m a n W c := by
  apply exists_partial_fraction_numerators _ (polePoint_injective n)
  apply lt_of_le_of_lt degree_le_natDegree
  apply WithBot.coe_lt_coe.mpr
  have hW := (natDegree_C_mul_le (normalization B m a n) W).trans_lt
    (hw.trans_lt (weightDegree_lt hdeg))
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow, numerator_natDegree]
  have hmul := Nat.mul_le_mul_right n hdeg.le
  nlinarith only [hW, hmul]

theorem Expands.unique {a n : ℕ} {W : Polynomial ℚ} {c d : Pole n → Fin a → ℚ}
    (hc : Expands W c) (hd : Expands W d) : c = d := by
  funext i j
  obtain ⟨u, hu, hcj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hc i
  obtain ⟨v, hv, hdj⟩ := local_coeff_of_partial_fractions _ (polePoint_injective n) _ _ hd i
  have huv : u = v := Units.ext (hu.symm.trans hv)
  subst v
  exact (hcj j).symm.trans (hdj j)

theorem poleExpansion_unique {B m a n : ℕ} {W : Polynomial ℚ} {c d : Pole n → Fin a → ℚ}
    (hc : IsPoleExpansion B m a n W c) (hd : IsPoleExpansion B m a n W d) : c = d := Expands.unique hc hd

theorem denominator_eq_pole_product (a n : ℕ) :
    denominator a n = ∏ i : Pole n, poleFactor polePoint a i := by
  change _ = ∏ i : Pole n, (X - C (-2 * (i.val : ℚ))) ^ a
  rw [Fin.prod_univ_eq_prod_range (fun h : ℕ ↦ (X - C (-2 * (h : ℚ))) ^ a)]
  unfold denominator
  apply prod_congr rfl
  intro i _
  rw [neg_mul, C_neg, sub_neg_eq_add]

/-- Evaluate the expansion away from the poles, over any characteristic-zero field. -/
theorem Expands.eval {a n : ℕ} {P : Polynomial ℚ} {c : Pole n → Fin a → ℚ}
    (hc : Expands P c) {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : Pole n, t - (polePoint i : K) ≠ 0) :
    P.eval₂ (Rat.castHom K) t / (denominator a n).eval₂ (Rat.castHom K) t =
      ∑ i, ∑ j, (c i j : K) / (t - (polePoint i : K)) ^ (a - (j : ℕ)) := by
  classical
  let g := eval₂RingHom (Rat.castHom K) t
  let l (i : Pole n) := t - (polePoint i : K)
  let Q := denominator a n
  have hg (p : Polynomial ℚ) : g p = p.eval₂ (Rat.castHom K) t := rfl
  have hC (a : ℚ) : g (C a) = (a : K) := by rw [hg, eval₂_C]; rfl
  have hX (i : Pole n) : g (X - C (polePoint i)) = l i := by
    rw [map_sub, hC, hg, eval₂_X]
  have hQ : g Q = ∏ i : Pole n, l i ^ a := by
    dsimp only [Q]
    rw [denominator_eq_pole_product, map_prod]
    simp only [poleFactor, map_pow, hX]
  have hQne : g Q ≠ 0 := by rw [hQ]; exact prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (ht i))
  change g P / g Q = _
  apply (div_eq_iff hQne).mpr
  change P = _ at hc
  rw [hc, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  have hprod : g (otherPoleFactors polePoint a i) = ∏ k ∈ (univ : Finset (Pole n)).erase i, l k ^ a := by
    simp only [otherPoleFactors, poleFactor, map_prod, map_pow, hX]
  have he : g Q = g (otherPoleFactors polePoint a i) * l i ^ a := by
    rw [hQ,hprod,prod_erase_mul _ _ (mem_univ i)]
  rw [smul_eq_C_mul, map_mul, hC, map_pow, hX, he]
  have hlj : l i ^ a = l i ^ (a-(j : ℕ)) * l i ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  rw [hlj]
  field_simp [ht i]
  ring

/-- Evaluate the expansion away from the poles, over any characteristic-zero field. -/
theorem poleExpansion_eval {B m a n : ℕ} {W : Polynomial ℚ} {c : Pole n → Fin a → ℚ}
    (hc : IsPoleExpansion B m a n W c) {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : ∀ i : Pole n, t - (polePoint i : K) ≠ 0) :
    (normalization B m a n : K) * W.eval₂ (Rat.castHom K) t *
        ((numerator B n).eval₂ (Rat.castHom K) t)^m / (denominator a n).eval₂ (Rat.castHom K) t =
      ∑ i, ∑ j, (c i j : K) / (t - (polePoint i : K)) ^ (a - (j : ℕ)) := by
  simpa only [weightedNumerator, eval₂_mul, eval₂_C, eval₂_pow, Rat.coe_castHom] using
    Expands.eval hc t ht

end ShiftedEvenBeta
