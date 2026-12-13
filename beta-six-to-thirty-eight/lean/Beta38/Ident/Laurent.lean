module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Laurent.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Ident

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

section Atoms

variable {K : Type*} [Field K] [CharZero K]

theorem laurentAt_polynomial (a : K) (p : K[X]) :
    laurentAt a (algebraMap K[X] (RatFunc K) p) = (((p.taylor a : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (algebraMap K[X] (RatFunc K) p)) = _
  rw [ratShift_polynomial]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
  rfl

theorem powerSeries_inv_coe (f : K⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : K⟦X⟧) : K⸨X⸩) = (f : K⸨X⸩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← PowerSeries.coe_mul, PowerSeries.inv_mul_cancel f hf, PowerSeries.coe_one]

theorem laurentAt_regular (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) :
    laurentAt a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      (((((p.taylor a : K[X]) : K⟦X⟧) * (((q.taylor a : K[X]) : K⟦X⟧)⁻¹)) : K⟦X⟧) : K⸨X⸩) := by
  rw [map_div₀, laurentAt_polynomial, laurentAt_polynomial, PowerSeries.coe_mul, powerSeries_inv_coe]
  · rfl
  · simpa [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero] using hq

theorem coeffAt_regular_neg (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) (j : ℤ) (hj : j < 0) :
    coeffAt a j (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) = 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_regular a p q hq, PowerSeries.coeff_coe, ite_eq_left hj]

theorem coeffAt_regular_zero (a : K) (p q : K[X]) (hq : q.eval a ≠ 0) :
    coeffAt a 0 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval a / q.eval a := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_regular a p q hq, PowerSeries.coeff_coe, ite_eq_right (lt_irrefl 0)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero, div_eq_mul_inv]

def ratPole (a : K) (k : ℕ) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (X - C a))⁻¹ ^ k

theorem ratPole_fraction (a : K) (k : ℕ) :
    ratPole a k = algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) ((X - C a) ^ k) := by
  simp [ratPole, div_eq_mul_inv, inv_pow]

theorem ratPole_shift (a t : K) (k : ℕ) : ratShift t (ratPole a k) = ratPole (a - t) k := by
  rw [ratPole_fraction, ratShift_fraction, ratPole_fraction]
  simp only [map_one, Polynomial.taylor_one, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
    Polynomial.taylor_C]
  congr 3
  ring

theorem laurentAt_pole_self (a : K) (k : ℕ) :
    laurentAt a (ratPole a k) = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift a (ratPole a k)) = _
  rw [ratPole_shift, sub_self]
  simp only [ratPole, map_zero, sub_zero, map_pow, map_inv₀, RatFunc.algebraMap_X,
    RatFunc.coe_X, HahnSeries.inv_single, inv_one]
  simp

theorem coeffAt_pole_self (a : K) (k : ℕ) (j : ℤ) :
    coeffAt a j (ratPole a k) = if j = -(k : ℤ) then 1 else 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_pole_self, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem coeffAt_pole_other_neg (a t : K) (k : ℕ) (hat : t ≠ a) (j : ℤ) (hj : j < 0) :
    coeffAt t j (ratPole a k) = 0 := by
  rw [ratPole_fraction]
  apply coeffAt_regular_neg t 1 ((X - C a) ^ k) _ j hj
  simpa using pow_ne_zero k (sub_ne_zero.mpr hat)

theorem coeffAt_pole_regular_zero (a t : K) (k : ℕ) (hat : t ≠ a) :
    coeffAt t 0 (ratPole a k) = 1 / (t - a) ^ k := by
  rw [ratPole_fraction, coeffAt_regular_zero]
  · simp
  · simpa using pow_ne_zero k (sub_ne_zero.mpr hat)

end Atoms

section Proper

variable {K : Type*} [Field K] [CharZero K]

def IsProperRational (f : RatFunc K) : Prop := f = 0 ∨ f.intDegree < 0

theorem IsProperRational.zero : IsProperRational (0 : RatFunc K) := Or.inl rfl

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

theorem IsProperRational.neg {f : RatFunc K} (hf : IsProperRational f) :
    IsProperRational (-f) := by
  rcases hf with rfl | hf
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa using hf)

theorem IsProperRational.sub {f g : RatFunc K} (hf : IsProperRational f)
    (hg : IsProperRational g) : IsProperRational (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsProperRational.smul (c : K) {f : RatFunc K} (hf : IsProperRational f) :
    IsProperRational (c • f) := by
  by_cases hc : c = 0
  · simp [hc, IsProperRational]
  rcases hf with rfl | hf
  · simp [IsProperRational]
  · right
    rw [RatFunc.smul_eq_C_mul, RatFunc.intDegree_mul
      (by simpa using RatFunc.C_injective.ne hc) (by intro h; simp [h] at hf), RatFunc.intDegree_C,
      zero_add]
    exact hf

theorem IsProperRational.sum {ι : Type*} (S : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ S, IsProperRational (f i)) : IsProperRational (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (IsProperRational.zero (K := K))
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isProperRational_fraction (p q : K[X]) (hq : q ≠ 0) (hd : p.natDegree < q.natDegree) :
    IsProperRational (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) := by
  by_cases hp : p = 0
  · simp [hp, IsProperRational]
  · right
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega

theorem isProperRational_pole (a : K) (k : ℕ) (hk : 0 < k) :
    IsProperRational (ratPole a k) := by
  rw [ratPole_fraction]
  apply isProperRational_fraction 1 ((X - C a) ^ k)
    (pow_ne_zero _ (Polynomial.monic_X_sub_C a).ne_zero)
  simpa using hk

theorem isProperRational_polynomial_iff (p : K[X]) :
    IsProperRational (algebraMap K[X] (RatFunc K) p) ↔ p = 0 := by
  constructor
  · rintro (h | h)
    · exact RatFunc.algebraMap_injective K (by simpa using h)
    · rw [RatFunc.intDegree_polynomial] at h
      omega
  · rintro rfl
    simp [IsProperRational]

def ptProd {ι : Type*} (S : Finset ι) (pt : ι → K) : K[X] := ∏ i ∈ S, (X - C (pt i))

theorem ptProd_monic {ι : Type*} (S : Finset ι) (pt : ι → K) : (ptProd S pt).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (pt i))

theorem ptProd_natDegree {ι : Type*} (S : Finset ι) (pt : ι → K) :
    (ptProd S pt).natDegree = S.card := by
  rw [ptProd, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (pt i))]
  simp

theorem partialFractions {ι : Type*} (S : Finset ι) (pt : ι → K) (hpt : Function.Injective pt)
    (m : ℕ) (p : K[X]) (hp : p.natDegree < (ptProd S pt ^ m).natDegree) :
    ∃ d : ι → Fin m → K,
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (ptProd S pt ^ m) =
        ∑ i ∈ S, ∑ k : Fin m, d i k • ratPole (pt i) (k.val + 1) := by
  classical
  let g : ι → K[X] := fun i => X - C (pt i)
  let gi : ι → RatFunc K := fun i => (algebraMap K[X] (RatFunc K) (g i))⁻¹
  have hg : ∀ i ∈ S, (g i).Monic := fun _ _ => Polynomial.monic_X_sub_C _
  have hgg : Set.Pairwise (S : Set ι) (fun i j => IsCoprime (g i) (g j)) :=
    fun i _ j _ hij => Polynomial.pairwise_coprime_X_sub_C hpt hij
  have hgi : ∀ i ∈ S, gi i * algebraMap K[X] (RatFunc K) (g i) = 1 :=
    fun i hi => inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (hg i hi).ne_zero)
  obtain ⟨q, r, hr, heq⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    p hg hgg (fun _ => m) hgi
  have hrC (i : ι) (hi : i ∈ S) (k : Fin m) : r i k = C ((r i k).coeff 0) := by
    apply Polynomial.eq_C_of_natDegree_eq_zero
    by_cases hz : r i k = 0
    · simp [hz]
    · have h := hr i hi k
      rw [show (g i).degree = 1 by exact Polynomial.degree_X_sub_C _] at h
      change (r i k).degree < (1 : ℕ) at h
      have hn := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr h
      omega
  let d : ι → Fin m → K := fun i k => (r i k).coeff 0
  have heq' : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (ptProd S pt ^ m) =
      algebraMap K[X] (RatFunc K) q +
        ∑ i ∈ S, ∑ k : Fin m, d i k • ratPole (pt i) (k.val + 1) := by
    convert heq using 1
    · simp [gi, g, ptProd, div_eq_mul_inv, map_prod, Finset.prod_pow, inv_pow]
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k _
      rw [hrC i hi k, RatFunc.smul_eq_C_mul]
      rfl
  have hf := isProperRational_fraction p (ptProd S pt ^ m)
    (pow_ne_zero _ (ptProd_monic S pt).ne_zero) hp
  have hs : IsProperRational (∑ i ∈ S, ∑ k : Fin m, d i k • ratPole (pt i) (k.val + 1)) := by
    apply IsProperRational.sum
    intro i _
    apply IsProperRational.sum
    intro k _
    exact (isProperRational_pole (pt i) (k.val + 1) (by omega)).smul (d i k)
  have hq : q = 0 := by
    apply (isProperRational_polynomial_iff q).mp
    convert hf.sub hs using 1
    rw [heq', add_sub_cancel_right]
  exact ⟨d, by simpa [hq] using heq'⟩

theorem sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ k : Fin m, g (k.val + 1) = ∑ l ∈ Finset.Icc 1 m, g l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

theorem partialFractions_Icc {ι : Type*} (S : Finset ι) (pt : ι → K) (hpt : Function.Injective pt)
    (m : ℕ) (p : K[X]) (hp : p.natDegree < (ptProd S pt ^ m).natDegree) :
    ∃ d : ι → ℕ → K,
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (ptProd S pt ^ m) =
        ∑ i ∈ S, ∑ l ∈ Finset.Icc 1 m, d i l • ratPole (pt i) l := by
  obtain ⟨d, hd⟩ := partialFractions S pt hpt m p hp
  refine ⟨fun i l => if h : l - 1 < m then d i ⟨l - 1, h⟩ else 0, ?_⟩
  rw [hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_fin_succ_eq_sum_Icc m (fun l => (if h : l - 1 < m then d i ⟨l - 1, h⟩ else 0) •
    ratPole (pt i) l)]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem coeffAt_recover {ι : Type*} (S : Finset ι) (L : Finset ℕ) (hL : ∀ l ∈ L, 0 < l)
    (pt : ι → K) (hpt : Function.Injective pt) (d : ι → ℕ → K) (f : RatFunc K)
    (hf : f = ∑ i ∈ S, ∑ l ∈ L, d i l • ratPole (pt i) l) (i : ι) (hi : i ∈ S) (l : ℕ)
    (hl : l ∈ L) : coeffAt (pt i) (-(l : ℤ)) f = d i l := by
  classical
  have hneg : -(l : ℤ) < 0 := by have := hL l hl; omega
  rw [hf]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · rw [coeffAt_pole_self, ite_eq_left rfl, mul_one]
    · intro l' _ hl'
      rw [coeffAt_pole_self, ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd hl h
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro l' _
    rw [coeffAt_pole_other_neg _ _ _ (fun h => hi' (hpt h).symm) _ hneg, mul_zero]
  · intro h; exact absurd hi h

end Proper

section Reflect

variable {K : Type*} [Field K] [CharZero K]

def ratReflect : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom Polynomial.algEquivAevalNegX.toAlgHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      Polynomial.algEquivAevalNegX.injective)

theorem ratReflect_fraction (p q : K[X]) :
    ratReflect (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (p.comp (-X)) / algebraMap K[X] (RatFunc K) (q.comp (-X)) := by
  exact RatFunc.map_apply_div Polynomial.algEquivAevalNegX.toAlgHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      Polynomial.algEquivAevalNegX.injective) p q

theorem ratReflect_polynomial (p : K[X]) :
    ratReflect (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (p.comp (-X)) := by
  simpa using ratReflect_fraction p 1

theorem ratReflect_pole (t : K) (k : ℕ) :
    ratReflect (ratPole t k) = (-1 : K) ^ k • ratPole (-t) k := by
  unfold ratPole
  rw [map_pow, map_inv₀, ratReflect_polynomial]
  have heq : (X - C t).comp (-X) = -(X - C (-t)) := by simp; ring
  rw [heq, map_neg, inv_neg, neg_pow, RatFunc.smul_eq_C_mul]
  simp only [map_pow, map_neg, map_one]

end Reflect

section CoeffMap

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

def ratMap (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective f f.injective))

theorem ratMap_fraction (f : K →+* L) (p q : K[X]) :
    ratMap f (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap L[X] (RatFunc L) (p.map f) / algebraMap L[X] (RatFunc L) (q.map f) := by
  exact RatFunc.map_apply_div (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective f f.injective)) p q

theorem ratMap_polynomial (f : K →+* L) (p : K[X]) :
    ratMap f (algebraMap K[X] (RatFunc K) p) = algebraMap L[X] (RatFunc L) (p.map f) := by
  simpa using ratMap_fraction f p 1

theorem ratMap_C (f : K →+* L) (a : K) : ratMap f (RatFunc.C a) = RatFunc.C (f a) := by
  simpa using ratMap_polynomial f (C a)

def laurentMap (f : K →+* L) : K⸨X⸩ →+* L⸨X⸩ where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

theorem laurentMap_polynomial (f : K →+* L) (p : K[X]) :
    laurentMap f (algebraMap K[X] K⸨X⸩ p) = algebraMap L[X] L⸨X⸩ (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial n a =>
    ext j
    simp only [Polynomial.map_monomial]
    change f ((algebraMap K[X] K⸨X⸩ (monomial n a)).coeff j) = _
    by_cases hj : j < 0 <;> by_cases hn : j.natAbs = n <;>
      simp [PowerSeries.coeff_coe, hj, hn, PowerSeries.coeff_monomial]

theorem laurentMap_ratFunc (f : K →+* L) (r : RatFunc K) :
    laurentMap f (algebraMap (RatFunc K) K⸨X⸩ r) = algebraMap (RatFunc L) L⸨X⸩ (ratMap f r) := by
  induction r using RatFunc.induction_on' with
  | _pq p q hq =>
    rw [RatFunc.mk_eq_div, ratMap_fraction]
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
      ← IsScalarTower.algebraMap_apply L[X] (RatFunc L) L⸨X⸩, laurentMap_polynomial]

theorem ratMap_shift (f : K →+* L) (a : K) (r : RatFunc K) :
    ratMap f (ratShift a r) = ratShift (f a) (ratMap f r) := by
  induction r using RatFunc.induction_on' with
  | _pq p q hq =>
    simp only [RatFunc.mk_eq_div, ratShift_fraction, ratMap_fraction]
    congr 1 <;> congr 1 <;> simp [Polynomial.taylor, Polynomial.map_comp]

theorem coeffAt_map (f : K →+* L) (a : K) (j : ℤ) (r : RatFunc K) :
    coeffAt (f a) j (ratMap f r) = f (coeffAt a j r) := by
  change (algebraMap (RatFunc L) L⸨X⸩ (ratShift (f a) (ratMap f r))).coeff j = _
  rw [← ratMap_shift, ← laurentMap_ratFunc]
  rfl

end CoeffMap

end Beta38.Ident
