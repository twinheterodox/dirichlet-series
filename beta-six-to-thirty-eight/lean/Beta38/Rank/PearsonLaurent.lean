module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonLaurent.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.Interfaces
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial Beta38
open scoped LaurentSeries PowerSeries RatFunc

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem ratShift_add (a b : K) (f : RatFunc K) :
    ratShift a (ratShift b f) = ratShift (a + b) f := by
  induction f using RatFunc.induction_on' with
  | _pq p q hq =>
    simp only [RatFunc.mk_eq_div, ratShift_fraction, Polynomial.taylor_taylor]

omit [CharZero K] in
theorem ratShift_zero (f : RatFunc K) : ratShift 0 f = f := by
  induction f using RatFunc.induction_on' with
  | _pq p q hq => simp only [RatFunc.mk_eq_div, ratShift_fraction, Polynomial.taylor_zero]

theorem coeffAt_apply (a : K) (j : ℤ) (f : RatFunc K) :
    coeffAt a j f = (laurentAt a f).coeff j := rfl

theorem coeffAt_shift (a b : K) (j : ℤ) (f : RatFunc K) :
    coeffAt a j (ratShift b f) = coeffAt (a + b) j f := by
  change (algebraMap (RatFunc K) K⸨X⸩ (ratShift a (ratShift b f))).coeff j = _
  rw [ratShift_add]
  rfl

theorem laurentAt_polynomial (a : K) (p : K[X]) :
    laurentAt a (algebraMap K[X] (RatFunc K) p) = (((p.taylor a : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (algebraMap K[X] (RatFunc K) p)) = _
  rw [ratShift_polynomial]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  rfl

theorem coeffAt_polynomial (a : K) (p : K[X]) (h : ℕ) :
    coeffAt a h (algebraMap K[X] (RatFunc K) p) = (p.taylor a).coeff h := by
  rw [coeffAt_apply, laurentAt_polynomial, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

theorem coeffAt_polynomial_neg (a : K) (p : K[X]) (j : ℤ) (hj : j < 0) :
    coeffAt a j (algebraMap K[X] (RatFunc K) p) = 0 := by
  rw [coeffAt_apply, laurentAt_polynomial, PowerSeries.coeff_coe, ite_eq_left hj]

omit [CharZero K] in
theorem powerSeries_inv_coe (f : K⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = (f : K⸨X⸩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← PowerSeries.coe_mul, PowerSeries.inv_mul_cancel f hf, PowerSeries.coe_one]

theorem laurentAt_regular (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) :
    laurentAt a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      (((((p.taylor a : K[X]) : K⟦X⟧) * (((q.taylor a : K[X]) : K⟦X⟧)⁻¹)) : K⟦X⟧) : K⸨X⸩) := by
  rw [map_div₀, laurentAt_polynomial, laurentAt_polynomial, PowerSeries.coe_mul,
    powerSeries_inv_coe]
  · rfl
  · simpa [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero] using hq

theorem coeffAt_regular_neg (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) (j : ℤ) (hj : j < 0) :
    coeffAt a j (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) = 0 := by
  rw [coeffAt_apply, laurentAt_regular a p q hq, PowerSeries.coeff_coe, ite_eq_left hj]

theorem coeffAt_boundary_factor (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) (r h : ℕ) (hh : h < r) :
    coeffAt a h (algebraMap K[X] (RatFunc K) ((X - C a) ^ r * p) /
      algebraMap K[X] (RatFunc K) q) = 0 := by
  rw [coeffAt_apply, laurentAt_regular a _ q hq, LaurentSeries.coeff_coe_powerSeries]
  simp only [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub,
    Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

def pole (a : K) (k : ℕ) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (X - C a))⁻¹ ^ k

omit [CharZero K] in
theorem pole_fraction (a : K) (k : ℕ) :
    pole a k = algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) ((X - C a) ^ k) := by
  simp [pole, div_eq_mul_inv, inv_pow]

omit [CharZero K] in
theorem pole_shift (a t : K) (k : ℕ) : ratShift t (pole a k) = pole (a - t) k := by
  rw [pole_fraction, ratShift_fraction, pole_fraction]
  simp only [map_one, Polynomial.taylor_one, Polynomial.taylor_pow,
    map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
  congr 3
  ring

theorem laurentAt_pole_self (a : K) (k : ℕ) :
    laurentAt a (pole a k) = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (pole a k)) = _
  rw [pole_shift, sub_self]
  simp only [pole, map_zero, sub_zero, map_pow, map_inv₀, RatFunc.algebraMap_X,
    RatFunc.coe_X, HahnSeries.inv_single, inv_one]
  simp

theorem coeffAt_pole_self (a : K) (k : ℕ) (j : ℤ) :
    coeffAt a j (pole a k) = if j = -(k : ℤ) then 1 else 0 := by
  rw [coeffAt_apply, laurentAt_pole_self, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem coeffAt_pole_other_neg (a t : K) (k : ℕ) (hat : t ≠ a) (j : ℤ) (hj : j < 0) :
    coeffAt t j (pole a k) = 0 := by
  rw [pole_fraction]
  apply coeffAt_regular_neg t 1 ((X - C a) ^ k) _ j hj
  simpa using pow_ne_zero k (sub_ne_zero.mpr hat)

def poleTaylorSeries (d : K) (k : ℕ) : K⟦X⟧ :=
  PowerSeries.C (d⁻¹ ^ k) * PowerSeries.rescale (-d⁻¹) (PowerSeries.invOneSubPow K k).val

omit [CharZero K] in
theorem poleTaylorSeries_mul (d : K) (hd : d ≠ 0) (k : ℕ) :
    poleTaylorSeries d k * (PowerSeries.X + PowerSeries.C d) ^ k = 1 := by
  have hp := congrArg (PowerSeries.rescale (-d⁻¹)) (PowerSeries.invOneSubPow K k).val_inv
  rw [map_mul, PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_pow, map_sub, map_one,
    PowerSeries.rescale_X] at hp
  have hD : (PowerSeries.X + PowerSeries.C d : K⟦X⟧) =
      PowerSeries.C d * (1 - PowerSeries.C (-d⁻¹) * PowerSeries.X) := by
    have hc : PowerSeries.C d * PowerSeries.C (-d⁻¹) = (-1 : K⟦X⟧) := by
      rw [← map_mul, mul_neg, mul_inv_cancel₀ hd, map_neg, map_one]
    rw [mul_sub, mul_one, ← mul_assoc, hc, neg_one_mul, sub_neg_eq_add, add_comm]
  rw [poleTaylorSeries, hD, mul_pow]
  calc
    _ = (PowerSeries.C (d⁻¹ ^ k) * PowerSeries.C d ^ k) *
        (PowerSeries.rescale (-d⁻¹) (PowerSeries.invOneSubPow K k).val *
          (1 - PowerSeries.C (-d⁻¹) * PowerSeries.X) ^ k) := by ring
    _ = 1 := by
      rw [hp, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd, one_pow, map_one, mul_one]

theorem poleTaylorSeries_coeff (d : K) (k h : ℕ) :
    PowerSeries.coeff h (poleTaylorSeries d (k + 1)) =
      (-1 : K) ^ h * (Nat.choose (k + h) h : K) / d ^ (k + h + 1) := by
  rw [poleTaylorSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, Nat.choose_symm_add]
  rw [neg_pow]
  simp only [div_eq_mul_inv, inv_pow]
  rw [show k + h + 1 = (k + 1) + h by omega, pow_add]
  ring

theorem laurentAt_pole_regular (a t : K) (hat : t ≠ a) (k : ℕ) :
    laurentAt t (pole a k) = (poleTaylorSeries (t - a) k : K⸨X⸩) := by
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hat
  have hmul := congrArg (fun f : K⟦X⟧ => (f : K⸨X⸩)) (poleTaylorSeries_mul (t - a) hd k)
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_add, PowerSeries.coe_X,
    PowerSeries.coe_C, PowerSeries.coe_one] at hmul
  have heq := eq_inv_of_mul_eq_one_left hmul
  rw [heq]
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift t (pole a k)) = _
  rw [pole_shift]
  simp only [pole, map_pow, map_inv₀, map_sub, RatFunc.algebraMap_X, RatFunc.coe_X]
  have hc (c : K) : algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) (C c)) =
      HahnSeries.C c := by
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
    simp
  simp only [hc, inv_pow]
  congr 2
  ring

theorem coeffAt_pole_regular (a t : K) (hat : t ≠ a) (k h : ℕ) :
    coeffAt t h (pole a (k + 1)) =
      (-1 : K) ^ h * (Nat.choose (k + h) h : K) / (t - a) ^ (k + h + 1) := by
  rw [coeffAt_apply, laurentAt_pole_regular a t hat, LaurentSeries.coeff_coe_powerSeries,
    poleTaylorSeries_coeff]

def IsProperRational (f : RatFunc K) : Prop := f = 0 ∨ f.intDegree < 0

omit [CharZero K] in
theorem IsProperRational.zero : IsProperRational (0 : RatFunc K) := Or.inl rfl

omit [CharZero K] in
theorem IsProperRational.add {f g : RatFunc K} (hf : IsProperRational f)
    (hg : IsProperRational g) : IsProperRational (f + g) := by
  rcases hf with rfl | hf
  · simpa using hg
  rcases hg with rfl | hg
  · simpa [IsProperRational] using (Or.inr hf : f = 0 ∨ f.intDegree < 0)
  by_cases hz : f + g = 0
  · exact Or.inl hz
  · exact Or.inr ((RatFunc.intDegree_add_le hz).trans_lt
      (max_lt hf hg))

omit [CharZero K] in
theorem IsProperRational.neg {f : RatFunc K} (hf : IsProperRational f) :
    IsProperRational (-f) := by
  rcases hf with rfl | hf
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa using hf)

omit [CharZero K] in
theorem IsProperRational.sub {f g : RatFunc K} (hf : IsProperRational f)
    (hg : IsProperRational g) : IsProperRational (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

omit [CharZero K] in
theorem IsProperRational.smul (c : K) {f : RatFunc K} (hf : IsProperRational f) :
    IsProperRational (c • f) := by
  by_cases hc : c = 0
  · simp [hc, IsProperRational]
  rcases hf with rfl | hf
  · simp [IsProperRational]
  · right
    rw [RatFunc.smul_eq_C_mul, RatFunc.intDegree_mul
      (by simpa using RatFunc.C_injective.ne hc) (by intro h; simp [h] at hf),
      RatFunc.intDegree_C, zero_add]
    exact hf

omit [CharZero K] in
theorem IsProperRational.sum {ι : Type*} (S : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ S, IsProperRational (f i)) : IsProperRational (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (IsProperRational.zero (K := K))
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [CharZero K] in
theorem isProperRational_fraction (p q : K[X]) (hq : q ≠ 0) (hd : p.natDegree < q.natDegree) :
    IsProperRational (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  by_cases hp : p = 0
  · simp [hp, IsProperRational]
  · right
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega

omit [CharZero K] in
theorem isProperRational_pole (a : K) (k : ℕ) (hk : 0 < k) :
    IsProperRational (pole a k) := by
  rw [pole_fraction]
  apply isProperRational_fraction 1 ((X - C a) ^ k)
    (pow_ne_zero _ (Polynomial.monic_X_sub_C a).ne_zero)
  simpa using hk

omit [CharZero K] in
theorem isProperRational_polynomial_iff (p : K[X]) :
    IsProperRational (algebraMap K[X] (RatFunc K) p) ↔ p = 0 := by
  constructor
  · rintro (h | h)
    · exact RatFunc.algebraMap_injective K (by simpa using h)
    · rw [RatFunc.intDegree_polynomial] at h
      omega
  · rintro rfl
    simp [IsProperRational]

def rootProd (S : Finset ℤ) (x : ℤ → K) : K[X] := ∏ c ∈ S, (X - C (x c))

omit [CharZero K] in
theorem rootProd_monic (S : Finset ℤ) (x : ℤ → K) : (rootProd S x).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

omit [CharZero K] in
theorem rootProd_natDegree (S : Finset ℤ) (x : ℤ → K) : (rootProd S x).natDegree = S.card := by
  rw [rootProd, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

omit [CharZero K] in
theorem partialFractions (S : Finset ℤ) (x : ℤ → K) (hx : Function.Injective x) (m : ℕ) (p : K[X]) :
    ∃ (q : K[X]) (c : ℤ → Fin m → K),
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (rootProd S x ^ m) =
      algebraMap K[X] (RatFunc K) q + ∑ j ∈ S, ∑ k : Fin m, c j k • pole (x j) (k.val + 1) := by
  classical
  let g : ℤ → K[X] := fun j => X - C (x j)
  let gi : ℤ → RatFunc K := fun j => (algebraMap K[X] (RatFunc K) (g j))⁻¹
  have hg : ∀ j ∈ S, (g j).Monic := fun _ _ => Polynomial.monic_X_sub_C _
  have hgg : Set.Pairwise (S : Set ℤ) (fun i j => IsCoprime (g i) (g j)) :=
    fun i _ j _ hij => Polynomial.pairwise_coprime_X_sub_C hx hij
  have hgi : ∀ j ∈ S, gi j * algebraMap K[X] (RatFunc K) (g j) = 1 :=
    fun j hj => inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (hg j hj).ne_zero)
  obtain ⟨q, r, hr, heq⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    p hg hgg (fun _ => m) hgi
  have hrC (j : ℤ) (hj : j ∈ S) (k : Fin m) : r j k = C ((r j k).coeff 0) := by
    apply Polynomial.eq_C_of_natDegree_eq_zero
    by_cases hz : r j k = 0
    · simp [hz]
    · have h := hr j hj k
      rw [show (g j).degree = 1 by exact Polynomial.degree_X_sub_C _] at h
      change (r j k).degree < (1 : ℕ) at h
      have hn := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr h
      omega
  refine ⟨q, fun j k => (r j k).coeff 0, ?_⟩
  convert heq using 1
  · simp [gi, g, rootProd, div_eq_mul_inv, map_prod, Finset.prod_pow, inv_pow]
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k _
    rw [hrC j hj k, RatFunc.smul_eq_C_mul]
    simp only [pole, gi, g, RatFunc.algebraMap_C]

theorem partialFractions_proper (S : Finset ℤ) (x : ℤ → K) (hx : Function.Injective x) (m : ℕ)
    (p : K[X]) (hp : p.natDegree < (rootProd S x ^ m).natDegree) :
    ∃ c : ℤ → Fin m → K,
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (rootProd S x ^ m) =
      ∑ j ∈ S, ∑ k : Fin m, c j k • pole (x j) (k.val + 1) := by
  obtain ⟨q, c, heq⟩ := partialFractions S x hx m p
  have hf := isProperRational_fraction p (rootProd S x ^ m)
    (pow_ne_zero _ (rootProd_monic S x).ne_zero) hp
  have hs : IsProperRational (∑ j ∈ S, ∑ k : Fin m, c j k • pole (x j) (k.val + 1)) := by
    apply IsProperRational.sum
    intro j _
    apply IsProperRational.sum
    intro k _
    exact (isProperRational_pole (x j) (k.val + 1) (by omega)).smul (c j k)
  have hq : q = 0 := by
    apply (isProperRational_polynomial_iff q).mp
    convert hf.sub hs using 1
    rw [heq, add_sub_cancel_right]
  exact ⟨c, by simpa [hq] using heq⟩

end Beta38.Rank.PE
