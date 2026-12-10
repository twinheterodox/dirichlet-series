module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! A finite pigeonhole form of Siegel's lemma with exact equations and
inequalities. Two lattice points are matched on the exact row values and
on the bins containing the values of the other rows. Subtracting the points
preserves the equality constraints and restricts each remaining value to
the width of one bin. -/

namespace EvenBeta

open Matrix Finset

private theorem abs_mulVec_le {ι σ : Type*} [Fintype ι]
    (A : Matrix σ ι ℤ) (x : ι → ℤ) (L : ℕ) (H : σ → ℕ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ L)
    (hH : ∀ i, (∑ j, |A i j|) ≤ (H i : ℤ)) (i : σ) :
    |(A *ᵥ x) i| ≤ (L : ℤ) * H i := by
  rw [mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * (L : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hx j).1]
      exact mul_le_mul_of_nonneg_left (hx j).2 (abs_nonneg _)
    _ = (∑ j, |A i j|) * (L : ℤ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (H i : ℤ) * (L : ℤ) := mul_le_mul_of_nonneg_right (hH i) (by positivity)
    _ = _ := mul_comm _ _

private theorem card_symmetricBox {σ : Type*} [Fintype σ] [DecidableEq σ] (B : σ → ℕ) :
    (Finset.Icc (fun i ↦ -(B i : ℤ)) (fun i ↦ (B i : ℤ))).card =
      ∏ i, (2 * B i + 1) := by
  rw [Pi.card_Icc]
  apply Finset.prod_congr rfl
  intro i _
  have h := Int.card_Icc_of_le (-(B i : ℤ)) (B i : ℤ) (by
    have hB := Int.natCast_nonneg (B i)
    omega)
  exact_mod_cast (by linarith only [h] :
    ((Finset.Icc (-(B i : ℤ)) (B i : ℤ)).card : ℤ) = 2 * (B i : ℤ) + 1)

private theorem abs_bin_le {z D : ℤ} (hD : 0 < D) (hz : |z| ≤ D) (G : ℕ) :
    |(z * G) / D| ≤ (G : ℤ) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  have hG : (0 : ℤ) ≤ (G : ℤ) := by positivity
  apply abs_le.mpr
  constructor
  · apply (Int.le_ediv_iff_mul_le hD).2
    calc
      _ = -D * G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo hG
  · exact (Int.ediv_le_iff_le_mul hD).2
      ((mul_le_mul_of_nonneg_right hhi hG).trans_lt (by rw [mul_comm]; omega))

private theorem abs_difference_lt_of_same_bin {x y D : ℤ} (hD : 0 < D)
    (h : x / D = y / D) : |x - y| < D := by
  have hx₁ := Int.ediv_mul_le x hD.ne'
  have hy₁ := Int.ediv_mul_le y hD.ne'
  have hx₂ := (Int.ediv_le_iff_le_mul hD).1 (le_refl (x / D))
  have hy₂ := (Int.ediv_le_iff_le_mul hD).1 (le_refl (y / D))
  rw [h] at hx₁ hx₂
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- Given enough integer points in a box, there is a nonzero integer
vector of coordinate size at most `L`. Every row of `A` vanishes on the
vector. The value of row `i` of `C` has size less than `L * J i / G i`
when `G i` is positive. The comparison of cardinalities records the cost
of exact equality and of each additional inequality separately. -/
theorem exists_integer_forms_of_box_card
    {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]
    (A : Matrix σ ι ℤ) (C : Matrix τ ι ℤ) (L : ℕ) (H : σ → ℕ) (J G : τ → ℕ)
    (hL : 0 < L) (hJ : ∀ i, 0 < J i)
    (hA : ∀ i, (∑ j, |A i j|) ≤ (H i : ℤ))
    (hC : ∀ i, (∑ j, |C i j|) ≤ (J i : ℤ))
    (hcard : (∏ i, (2 * (L * H i) + 1)) * (∏ i, (2 * G i + 1)) <
      (L + 1) ^ Fintype.card ι) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ j, |z j| ≤ (L : ℤ)) ∧ A *ᵥ z = 0 ∧
      ∀ i, |(C *ᵥ z) i| * (G i : ℤ) < (L : ℤ) * J i := by
  classical
  let source : Finset (ι → ℤ) := Finset.Icc 0 (fun _ ↦ (L : ℤ))
  let equalities : Finset (σ → ℤ) := Finset.Icc
    (fun i ↦ -((L * H i : ℕ) : ℤ)) (fun i ↦ ((L * H i : ℕ) : ℤ))
  let inequalities : Finset (τ → ℤ) := Finset.Icc
    (fun i ↦ -(G i : ℤ)) (fun i ↦ (G i : ℤ))
  let bin (i : τ) := (L : ℤ) * J i
  have hbin (i : τ) : 0 < bin i :=
    mul_pos (by exact_mod_cast hL) (by exact_mod_cast hJ i)
  let f (x : ι → ℤ) := (A *ᵥ x, fun i ↦ ((C *ᵥ x) i * (G i : ℤ)) / bin i)
  have hsource : source.card = (L + 1) ^ Fintype.card ι := by
    simp [source, Pi.card_Icc]
  have hcounts : (equalities.product inequalities).card < source.card := by
    change (equalities ×ˢ inequalities).card < source.card
    rw [hsource, Finset.card_product]
    simpa only [equalities, inequalities, card_symmetricBox] using hcard
  have hmaps : Set.MapsTo f (↑source) (↑(equalities.product inequalities)) := by
    intro x hx
    have hx' (j : ι) : 0 ≤ x j ∧ x j ≤ (L : ℤ) := by
      have h := Finset.mem_Icc.mp hx
      exact ⟨h.1 j, h.2 j⟩
    apply Finset.mem_product.mpr
    constructor
    · have hv (i : σ) : |(A *ᵥ x) i| ≤ ((L * H i : ℕ) : ℤ) := by
        simpa only [Nat.cast_mul] using abs_mulVec_le A x L H hx' hA i
      apply Finset.mem_Icc.mpr
      exact ⟨fun i ↦ (abs_le.mp (hv i)).1, fun i ↦ (abs_le.mp (hv i)).2⟩
    · have hv (i : τ) := abs_bin_le (hbin i) (abs_mulVec_le C x L J hx' hC i) (G i)
      apply Finset.mem_Icc.mpr
      exact ⟨fun i ↦ (abs_le.mp (hv i)).1, fun i ↦ (abs_le.mp (hv i)).2⟩
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcounts hmaps
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hx₀, hxL⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy₀, hyL⟩ := Finset.mem_Icc.mp hy
    rw [Pi.sub_apply, abs_le]
    have hx₀j : (0 : ℤ) ≤ x j := hx₀ j
    have hy₀j : (0 : ℤ) ≤ y j := hy₀ j
    have hxLj : x j ≤ L := hxL j
    have hyLj : y j ≤ L := hyL j
    omega
  · rw [Matrix.mulVec_sub, sub_eq_zero]
    exact congrArg Prod.fst heq
  · intro i
    have h := abs_difference_lt_of_same_bin (hbin i) (congrFun (congrArg Prod.snd heq) i)
    change |(C *ᵥ x) i * (G i : ℤ) - (C *ᵥ y) i * (G i : ℤ)| < bin i at h
    rwa [← sub_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
      ← Pi.sub_apply, ← Matrix.mulVec_sub] at h

/-- Solve the cardinality condition with the floor of an explicit root.
Only the exact equations reduce the dimension in the exponent. -/
theorem exists_integer_forms_of_row_bounds
    {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]
    (A : Matrix σ ι ℤ) (C : Matrix τ ι ℤ) (H : σ → ℕ) (J G : τ → ℕ)
    (hdim : Fintype.card σ < Fintype.card ι) (hH : ∀ i, 0 < H i) (hJ : ∀ i, 0 < J i)
    (hA : ∀ i, (∑ j, |A i j|) ≤ (H i : ℤ))
    (hC : ∀ i, (∑ j, |C i j|) ≤ (J i : ℤ)) :
    let X : ℝ := ((∏ i, (2 * H i : ℕ)) * (∏ i, (2 * G i + 1 : ℕ)) : ℕ) ^
      (((Fintype.card ι - Fintype.card σ : ℕ) : ℝ)⁻¹)
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ j, (|z j| : ℝ) ≤ X) ∧ A *ᵥ z = 0 ∧
      ∀ i, (|(C *ᵥ z) i| : ℝ) * (G i : ℝ) < X * J i := by
  dsimp only
  let U := ∏ i, (2 * H i : ℕ)
  let V := ∏ i, (2 * G i + 1 : ℕ)
  let d := Fintype.card ι - Fintype.card σ
  let X := ((U * V : ℕ) : ℝ) ^ (d : ℝ)⁻¹
  have hU : 0 < U := Finset.prod_pos fun i _ ↦ Nat.mul_pos (by decide) (hH i)
  have hV : 0 < V := Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  have hUV : (1 : ℝ) ≤ ((U * V : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hU hV
  have hd : 0 < d := Nat.sub_pos_of_lt hdim
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hX : 1 ≤ X := Real.one_le_rpow hUV (by positivity)
  let L := ⌊X⌋₊
  have hL : 0 < L := by
    change 1 ≤ ⌊X⌋₊
    exact (Nat.le_floor_iff (by linarith)).2 (by simpa using hX)
  have hroot : X ^ d = ((U * V : ℕ) : ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ ((U * V : ℕ) : ℝ)),
      inv_mul_cancel₀ hd', Real.rpow_one]
  have hpow : U * V < (L + 1) ^ d := by
    exact_mod_cast hroot ▸ pow_lt_pow_left₀ (Nat.lt_floor_add_one X) (by linarith) hd.ne'
  have hsum :
      (∏ i, (2 * (L * H i) + 1)) ≤ (L + 1) ^ Fintype.card σ * U := by
    dsimp only [U]
    rw [← Finset.card_univ (α := σ), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i _
    calc
      _ ≤ 2 * (L * H i) + 2 * H i := by have := hH i; omega
      _ = _ := by ring
  have hcard := calc
    (∏ i, (2 * (L * H i) + 1)) * V ≤ ((L + 1) ^ Fintype.card σ * U) * V :=
      Nat.mul_le_mul_right _ hsum
    _ < (L + 1) ^ Fintype.card ι := by
      rw [mul_assoc]
      have heq : Fintype.card σ + d = Fintype.card ι := by dsimp only [d]; omega
      calc
        _ < (L + 1) ^ Fintype.card σ * (L + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_left hpow (pow_pos (Nat.succ_pos L) _)
        _ = _ := by rw [← pow_add, heq]
  obtain ⟨z, hz, hzL, hzA, hzC⟩ := exists_integer_forms_of_box_card A C L H J G hL hJ hA hC hcard
  have hLX : (L : ℝ) ≤ X := Nat.floor_le (by linarith)
  refine ⟨z, hz, fun j ↦ ?_, hzA, fun i ↦ ?_⟩
  · exact (show (|z j| : ℝ) ≤ (L : ℝ) by exact_mod_cast hzL j).trans hLX
  · exact (show (|(C *ᵥ z) i| : ℝ) * (G i : ℝ) < (L : ℝ) * J i by
      exact_mod_cast hzC i).trans_le (mul_le_mul_of_nonneg_right hLX (by positivity))

end EvenBeta
