module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalLaurent.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.Interfaces

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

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

theorem coeffAt_polynomial_nat (a : K) (p : K[X]) (k : ℕ) :
    coeffAt a (k : ℤ) (algebraMap K[X] (RatFunc K) p) = (p.taylor a).coeff k := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_polynomial, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

theorem coeffAt_polynomial_neg (a : K) (p : K[X]) (j : ℤ) (hj : j < 0) :
    coeffAt a j (algebraMap K[X] (RatFunc K) p) = 0 := by
  change (laurentAt a _).coeff _ = _
  rw [laurentAt_polynomial, PowerSeries.coeff_coe, ite_eq_left hj]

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

def poleTaylorSeries (d : K) (k : ℕ) : K⟦X⟧ :=
  PowerSeries.C (d⁻¹ ^ k) * PowerSeries.rescale (-d⁻¹) (PowerSeries.invOneSubPow K k).val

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
    _ = 1 := by rw [hp, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd, one_pow, map_one, mul_one]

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
    laurentAt t (ratPole a k) = (poleTaylorSeries (t - a) k : K⸨X⸩) := by
  have hd : t - a ≠ 0 := sub_ne_zero.mpr hat
  have hmul := congrArg (fun f : K⟦X⟧ => (f : K⸨X⸩)) (poleTaylorSeries_mul (t - a) hd k)
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_add, PowerSeries.coe_X,
    PowerSeries.coe_C, PowerSeries.coe_one] at hmul
  have heq := eq_inv_of_mul_eq_one_left hmul
  rw [heq]
  change algebraMap (RatFunc K) K⸨X⸩ (ratShift t (ratPole a k)) = _
  rw [ratPole_shift]
  simp only [ratPole, map_pow, map_inv₀, map_sub, RatFunc.algebraMap_X, RatFunc.coe_X]
  have hc (c : K) : algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) (C c)) =
      HahnSeries.C c := by
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]
    simp
  simp only [hc, inv_pow]
  congr 2
  ring

theorem coeffAt_pole_regular (a t : K) (hat : t ≠ a) (k h : ℕ) :
    coeffAt t h (ratPole a (k + 1)) =
      (-1 : K) ^ h * (Nat.choose (k + h) h : K) / (t - a) ^ (k + h + 1) := by
  change (laurentAt t _).coeff _ = _
  rw [laurentAt_pole_regular a t hat, LaurentSeries.coeff_coe_powerSeries, poleTaylorSeries_coeff]

theorem coeffAt_four_pole (a t : K) (hat : t ≠ a) (l : ℕ) (hl : 1 ≤ l) :
    coeffAt t (4 : ℕ) (ratPole a l) = ((l + 3).choose 4 : K) / (t - a) ^ (l + 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [coeffAt_pole_regular a t hat k 4, show k + 4 = k + 1 + 3 by ring,
    show k + 1 + 3 + 1 = k + 1 + 4 by ring]
  norm_num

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

section Test

theorem halfPt_injective : Function.Injective (halfPt (K := ℚ)) := by
  intro c c' h
  simp only [halfPt, add_left_inj, Int.cast_inj] at h
  exact h

theorem Ico_succ_eq (a : ℕ) :
    Finset.Ico (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ) =
      insert (-(a : ℤ) - 1) (insert (a : ℤ) (Finset.Ico (-(a : ℤ)) a)) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

theorem Dhpoly_eq_ptProd (a : ℕ) :
    Dhpoly (K := ℚ) a = ptProd (Finset.Ico (-(a : ℤ)) a) halfPt := by
  induction a with
  | zero => simp [Dhpoly, ptProd]
  | succ a ih =>
    have h1 : halfPt (K := ℚ) (-(a : ℤ) - 1) = -((a : ℚ) + 1 / 2) := by
      simp only [halfPt]; push_cast; ring
    have h2 : halfPt (K := ℚ) (a : ℤ) = (a : ℚ) + 1 / 2 := by simp [halfPt]
    have hfac : (X ^ 2 - C (((a : ℚ) + 1 / 2) ^ 2) : ℚ[X]) =
        (X - C (halfPt (-(a : ℤ) - 1))) * (X - C (halfPt (a : ℤ))) := by
      rw [h1, h2, map_neg, map_pow]
      ring
    rw [Dhpoly, Finset.prod_range_succ, ← Dhpoly, ih, ptProd, ptProd, Ico_succ_eq,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), hfac]
    ring

theorem Dhpoly_monic (a : ℕ) : (Dhpoly (K := ℚ) a).Monic := by
  rw [Dhpoly_eq_ptProd]; exact ptProd_monic _ _

theorem Dhpoly_natDegree (a : ℕ) : (Dhpoly (K := ℚ) a).natDegree = 2 * a := by
  rw [Dhpoly_eq_ptProd, ptProd_natDegree, Int.card_Ico]
  omega

theorem profileA_le (i : Fin 34) : profileA i ≤ 557 := by fin_cases i <;> decide

theorem aN_le_a1 (n : ℕ) (i : Fin 34) : aN n i ≤ 557 * n := by
  simp only [aN]
  exact Nat.mul_le_mul_right n (profileA_le i)

theorem aN_zero (n : ℕ) : aN n 0 = 557 * n := by simp [aN, profileA]

theorem aN_le_bN (n : ℕ) (i : Fin 34) : aN n i ≤ bN n := by
  have := aN_le_a1 n i
  simp only [bN]; omega

theorem sum_aN (n : ℕ) : ∑ i, aN n i = 17979 * n := by
  simp only [aN, ← Finset.sum_mul]
  congr 1

def padFactor (a b : ℕ) : ℚ[X] :=
  ptProd (Finset.Ico (-(b : ℤ)) b \ Finset.Ico (-(a : ℤ)) a) halfPt

theorem padFactor_mul (a b : ℕ) (hab : a ≤ b) : padFactor a b * Dhpoly a = Dhpoly b := by
  rw [Dhpoly_eq_ptProd, Dhpoly_eq_ptProd, padFactor, ptProd, ptProd, ptProd,
    Finset.prod_sdiff (Finset.Ico_subset_Ico (by omega) (by omega))]

theorem padFactor_monic (a b : ℕ) : (padFactor a b).Monic := ptProd_monic _ _

def padPoly (n : ℕ) : ℚ[X] := ∏ i, padFactor (aN n i) (bN n)

theorem padPoly_mul (n : ℕ) : padPoly n * denPoly n = Dhpoly (bN n) ^ 34 := by
  rw [padPoly, denPoly, ← Finset.prod_mul_distrib]
  simp_rw [padFactor_mul _ _ (aN_le_bN n _)]
  simp

theorem padPoly_monic (n : ℕ) : (padPoly n).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _i _ => padFactor_monic _ _)

theorem denPoly_monic (n : ℕ) : (denPoly (K := ℚ) n).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _i _ => Dhpoly_monic _)

theorem denPoly_natDegree (n : ℕ) : (denPoly (K := ℚ) n).natDegree = 35958 * n := by
  rw [denPoly, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Dhpoly_monic _)]
  simp_rw [Dhpoly_natDegree]
  rw [← Finset.mul_sum, sum_aN]
  ring

theorem Dpoly_monic (b : ℕ) : (Dpoly (K := ℚ) b).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _j _ => Polynomial.monic_X_add_C _)

theorem Dpoly_natDegree (b : ℕ) : (Dpoly (K := ℚ) b).natDegree = 2 * b + 1 := by
  rw [Dpoly, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
  omega

theorem numPoly_natDegree (n : ℕ) : (numPoly (K := ℚ) n).natDegree = 5 * (2 * bN n + 1) := by
  rw [numPoly, (Dpoly_monic _).natDegree_pow, Dpoly_natDegree]

def padNum (n : ℕ) (P : ℚ[X]) : ℚ[X] :=
  C (normConst n : ℚ) * (numPoly n * P.comp (X ^ 2)) * padPoly n

theorem testRat_fraction (n : ℕ) (P : ℚ[X]) :
    testRat n P = algebraMap ℚ[X] (RatFunc ℚ) (C (normConst n : ℚ) * (numPoly n * P.comp (X ^ 2))) /
      algebraMap ℚ[X] (RatFunc ℚ) (denPoly n) := by
  change RatFunc.C _ * (_ / _) = _
  rw [map_mul (algebraMap ℚ[X] (RatFunc ℚ)) (C _), RatFunc.algebraMap_C, mul_div_assoc, Rat.cast_id]

theorem testRat_padded (n : ℕ) (P : ℚ[X]) :
    testRat n P = algebraMap ℚ[X] (RatFunc ℚ) (padNum n P) /
      algebraMap ℚ[X] (RatFunc ℚ) (Dhpoly (bN n) ^ 34) := by
  have hden : algebraMap ℚ[X] (RatFunc ℚ) (denPoly n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (denPoly_monic n).ne_zero
  have hpad : algebraMap ℚ[X] (RatFunc ℚ) (padPoly n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (padPoly_monic n).ne_zero
  rw [testRat_fraction, ← padPoly_mul, padNum,
    div_eq_div_iff hden (by rw [map_mul]; exact mul_ne_zero hpad hden)]
  simp only [map_mul]
  ring

theorem padNum_natDegree_lt (n : ℕ) (hn : 1 ≤ n) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    (padNum n P).natDegree < (Dhpoly (K := ℚ) (bN n) ^ 34).natDegree := by
  have hpd : (padPoly n).natDegree + 35958 * n = 34 * (2 * bN n) := by
    have h := congrArg Polynomial.natDegree (padPoly_mul n)
    rw [Polynomial.natDegree_mul (padPoly_monic n).ne_zero (denPoly_monic n).ne_zero,
      denPoly_natDegree, (Dhpoly_monic _).natDegree_pow, Dhpoly_natDegree] at h
    exact h
  rw [(Dhpoly_monic _).natDegree_pow, Dhpoly_natDegree]
  have h1 := Polynomial.natDegree_mul_le (p := C (normConst n : ℚ) * (numPoly n * P.comp (X ^ 2)))
    (q := padPoly n)
  have h2 := Polynomial.natDegree_C_mul_le (normConst n : ℚ) (numPoly n * P.comp (X ^ 2))
  have h3 := Polynomial.natDegree_mul_le (p := numPoly (K := ℚ) n) (q := P.comp (X ^ 2))
  have h4 : (P.comp (X ^ 2 : ℚ[X])).natDegree = P.natDegree * 2 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  rw [numPoly_natDegree, h4] at h3
  unfold padNum
  simp only [bN, Nn] at *
  omega

theorem testRat_partialFractions (n : ℕ) (hn : 1 ≤ n) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    testRat n P = ∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n), ∑ l ∈ Finset.Icc (1 : ℕ) 34,
      coeffAt (halfPt c) (-(l : ℤ)) (testRat n P) • ratPole (halfPt c) l := by
  have hdeg := padNum_natDegree_lt n hn P hP
  rw [Dhpoly_eq_ptProd] at hdeg
  obtain ⟨d, hd⟩ := partialFractions_Icc _ halfPt halfPt_injective 34 (padNum n P) hdeg
  have hf : testRat n P = ∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n), ∑ l ∈ Finset.Icc 1 34,
      d c l • ratPole (halfPt c) l := by
    rw [testRat_padded, Dhpoly_eq_ptProd, hd]
  conv_lhs => rw [hf]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro l hl
  rw [show coeffAt (halfPt c) (-(l : ℤ)) (testRat n P) = d c l from coeffAt_recover _ (Finset.Icc 1 34)
    (fun l hl => by simp at hl; omega) halfPt halfPt_injective d (testRat n P) hf c hc l hl]

theorem testRat_factor (n : ℕ) (P : ℚ[X]) :
    testRat n P = RatFunc.C (normConst n : ℚ) *
      (∏ j ∈ Finset.Icc (-(bN n : ℤ)) (bN n), algebraMap ℚ[X] (RatFunc ℚ) (X + C (j : ℚ))) ^ 5 *
      algebraMap ℚ[X] (RatFunc ℚ) (P.comp (X ^ 2)) *
      ∏ i, ∏ c ∈ Finset.Ico (-(aN n i : ℤ)) (aN n i), (algebraMap ℚ[X] (RatFunc ℚ) (X - C (halfPt c)))⁻¹ := by
  change RatFunc.C _ * (_ / _) = _
  rw [Rat.cast_id, div_eq_mul_inv]
  simp only [denPoly, Dhpoly_eq_ptProd, ptProd, map_prod, ← Finset.prod_inv_distrib, numPoly, Dpoly,
    map_mul, map_pow]
  ring

end Test

end Beta38.Arith.LO
