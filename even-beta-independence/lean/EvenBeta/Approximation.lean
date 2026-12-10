module

public import EvenBeta.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

/-! The simultaneous approximation step used to obtain a weak-rank
linear-independence criterion over the rationals. -/

namespace EvenBeta

/-- The pigeonhole argument in a unit cube gives one small common
denominator for an arbitrary finite family of real numbers. -/
theorem simultaneous_approximation {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
      ∃ p : ι → ℤ, ∀ i, |(q : ℝ) * θ i - (p i : ℝ)| < 1 / (Q : ℝ) := by
  classical
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let N := Q ^ Fintype.card ι
  let bucket (a : Fin (N + 1)) (i : ι) : Fin Q :=
    ⟨⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * θ i)⌋₊,
      (Nat.floor_lt (mul_nonneg hQ'.le (Int.fract_nonneg _))).2 (by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((a.val : ℝ) * θ i)) hQ')⟩
  have hcard : Fintype.card (ι → Fin Q) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  obtain ⟨a, b, hab, hbucket⟩ : ∃ a b : Fin (N + 1), a.val < b.val ∧ bucket a = bucket b := by
    have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, heq.symm⟩
  let q := b.val - a.val
  have hb := b.isLt
  refine ⟨q, by dsimp [q]; omega, by dsimp [q]; omega,
    fun i ↦ ⌊(b.val : ℝ) * θ i⌋ - ⌊(a.val : ℝ) * θ i⌋, ?_⟩
  intro i
  let x := Int.fract ((a.val : ℝ) * θ i)
  let y := Int.fract ((b.val : ℝ) * θ i)
  have hfloor : ⌊(Q : ℝ) * x⌋₊ = ⌊(Q : ℝ) * y⌋₊ :=
    congrArg Fin.val (congrFun hbucket i)
  have hxl := Nat.floor_le (mul_nonneg hQ'.le (Int.fract_nonneg ((a.val : ℝ) * θ i)))
  have hyl := Nat.floor_le (mul_nonneg hQ'.le (Int.fract_nonneg ((b.val : ℝ) * θ i)))
  have hxu := Nat.lt_floor_add_one ((Q : ℝ) * x)
  have hyu := Nat.lt_floor_add_one ((Q : ℝ) * y)
  change (⌊(Q : ℝ) * x⌋₊ : ℝ) ≤ (Q : ℝ) * x at hxl
  change (⌊(Q : ℝ) * y⌋₊ : ℝ) ≤ (Q : ℝ) * y at hyl
  rw [hfloor] at hxl hxu
  have hdiff : |(Q : ℝ) * y - (Q : ℝ) * x| < 1 := by
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hQ'] at hdiff
  have hvalue : (q : ℝ) * θ i -
      ((⌊(b.val : ℝ) * θ i⌋ - ⌊(a.val : ℝ) * θ i⌋ : ℤ) : ℝ) = y - x := by
    change (((b.val - a.val : ℕ) : ℝ) * θ i - _) =
      ((b.val : ℝ) * θ i - (⌊(b.val : ℝ) * θ i⌋ : ℝ)) -
        ((a.val : ℝ) * θ i - (⌊(a.val : ℝ) * θ i⌋ : ℝ))
    rw [Nat.cast_sub hab.le, Int.cast_sub]
    ring
  rw [hvalue]
  exact (lt_div_iff₀ hQ').2 (by simpa only [mul_comm] using hdiff)

/-- A denominator-cleared coordinate system with the constant coordinate
distinguished. The other basis values are indexed by `β`. -/
structure IntegerCoordinates {ι β : Type*} [Fintype β] (θ : ι → ℝ) (zero : ι) where
  denominator : ℕ
  pos : 0 < denominator
  basisValues : β → ℝ
  constant : ι → ℤ
  coeff : ι → β → ℤ
  value_eq : ∀ i, (denominator : ℝ) * θ i =
    (constant i : ℝ) + ∑ j, (coeff i j : ℝ) * basisValues j
  constant_zero : constant zero = denominator
  coeff_zero : ∀ j, coeff zero j = 0

/-- The finite contradiction behind the weak-rank criterion. A sufficiently
small vector of integer linear forms conflicts with the weak rank condition,
by simultaneous approximation of the basis values other than one. -/
theorem integer_forms_contradiction {ι β ρ : Type*} [Fintype ι] [Fintype β]
    {θ : ι → ℝ} {zero : ι} (coords : IntegerCoordinates (β := β) θ zero)
    (L : ρ → ι → ℤ)
    (rank : ∀ z : ι → ℚ, (∀ i, ∑ j, (L i j : ℚ) * z j = 0) → z zero = 0)
    {Q : ℕ} (hQ : 0 < Q)
    (small : ∀ i, (Q : ℝ) ^ Fintype.card β * (coords.denominator : ℝ) *
        |∑ j, (L i j : ℝ) * θ j| +
          (∑ j, |(L i j : ℝ)| * ∑ t, |(coords.coeff j t : ℝ)|) / (Q : ℝ) < 1) :
    False := by
  classical
  obtain ⟨q, hq, hQd, p, hp⟩ := simultaneous_approximation coords.basisValues hQ
  let z (i : ι) : ℤ := coords.constant i * (q : ℤ) + ∑ j, coords.coeff i j * p j
  have hq' : (q : ℝ) ≤ (Q : ℝ) ^ Fintype.card β := by exact_mod_cast hQd
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let err (i : ι) : ℝ := (z i : ℝ) - (q : ℝ) * ((coords.denominator : ℝ) * θ i)
  have err_eq (i : ι) : err i = ∑ j, (coords.coeff i j : ℝ) *
      ((p j : ℝ) - (q : ℝ) * coords.basisValues j) := by
    change (z i : ℝ) - (q : ℝ) * ((coords.denominator : ℝ) * θ i) = _
    rw [coords.value_eq i]
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
    have hmul : (∑ j, (q : ℝ) * ((coords.coeff i j : ℝ) * coords.basisValues j)) =
        ∑ j, (coords.coeff i j : ℝ) * ((q : ℝ) * coords.basisValues j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hmul]
    ring
  have err_le (i : ι) : |err i| ≤ (∑ j, |(coords.coeff i j : ℝ)|) / (Q : ℝ) := by
    rw [err_eq, div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using (hp j).le) (abs_nonneg _)
  have hzero (i : ρ) : (∑ j, L i j * z j) = 0 := by
    let W : ℤ := ∑ j, L i j * z j
    have hW : (W : ℝ) =
        (q : ℝ) * (coords.denominator : ℝ) * (∑ j, (L i j : ℝ) * θ j) +
          ∑ j, (L i j : ℝ) * err j := by
      dsimp [W, err]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hmul : (∑ j, (L i j : ℝ) * ((q : ℝ) * ((coords.denominator : ℝ) * θ j))) =
          ∑ j, (q : ℝ) * (coords.denominator : ℝ) * ((L i j : ℝ) * θ j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hmul]
      ring
    have hmain : |(q : ℝ) * (coords.denominator : ℝ) * (∑ j, (L i j : ℝ) * θ j)| ≤
        (Q : ℝ) ^ Fintype.card β * (coords.denominator : ℝ) * |∑ j, (L i j : ℝ) * θ j| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) * (coords.denominator : ℝ))]
      gcongr
    have herror : |∑ j, (L i j : ℝ) * err j| ≤
        (∑ j, |(L i j : ℝ)| * ∑ t, |(coords.coeff j t : ℝ)|) / (Q : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (err_le j) (abs_nonneg _)
    have habs : |(W : ℝ)| < 1 := by
      rw [hW]
      exact (abs_add_le _ _).trans_lt ((add_le_add hmain herror).trans_lt (small i))
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    have hl' : -1 < W := by exact_mod_cast hl
    have hu' : W < 1 := by exact_mod_cast hu
    exact show W = 0 by omega
  have hz : (z zero : ℚ) = 0 := rank (fun i ↦ (z i : ℚ)) (fun i ↦ by exact_mod_cast hzero i)
  have hz' : z zero = 0 := by exact_mod_cast hz
  have hconst : z zero = (coords.denominator : ℤ) * (q : ℤ) := by
    simp [z, coords.constant_zero, coords.coeff_zero]
  have hpos : (0 : ℤ) < (coords.denominator : ℤ) * (q : ℤ) :=
    mul_pos (by exact_mod_cast coords.pos) (by exact_mod_cast hq)
  exact hpos.ne' (hconst.symm.trans hz')

end EvenBeta
