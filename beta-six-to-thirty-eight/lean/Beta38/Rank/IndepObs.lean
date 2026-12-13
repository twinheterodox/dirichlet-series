module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepObs.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepOutline
public import Beta38.Rank.IndepProducts
public import Mathlib.Algebra.Polynomial.PartialFractions
public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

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
      (by simpa using RatFunc.C_injective.ne hc) (by intro h; simp [h] at hf),
      RatFunc.intDegree_C, zero_add]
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
    IsProperRational (rf p / rf q) := by
  by_cases hp : p = 0
  · simp [hp, IsProperRational]
  · right
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    omega

theorem isProperRational_pole (a : K) (k : ℕ) (hk : 0 < k) : IsProperRational (pole a k) := by
  rw [pole_fraction]
  apply isProperRational_fraction 1 ((X - C a) ^ k)
    (pow_ne_zero _ (Polynomial.monic_X_sub_C a).ne_zero)
  simpa using hk

theorem isProperRational_polynomial_iff (p : K[X]) : IsProperRational (rf p) ↔ p = 0 := by
  constructor
  · rintro (h | h)
    · exact RatFunc.algebraMap_injective K (by simpa using h)
    · rw [RatFunc.intDegree_polynomial] at h
      omega
  · rintro rfl
    simp [IsProperRational]

theorem half_partialFractions (S : Finset ℤ) (m : ℕ) (p : K[X])
    (hp : p.natDegree < (hprod (K := K) S ^ m).natDegree) :
    ∃ e : ℤ → Fin m → K,
      rf p / rf (hprod S ^ m) = ∑ c ∈ S, ∑ k : Fin m, e c k • pole (halfPt c : K) (k.val + 1) := by
  classical
  let g : ℤ → K[X] := fun c => X - C (halfPt c : K)
  let gi : ℤ → RatFunc K := fun c => (rf (g c))⁻¹
  have hg : ∀ c ∈ S, (g c).Monic := fun _ _ => Polynomial.monic_X_sub_C _
  have hgg : Set.Pairwise (S : Set ℤ) (fun i j => IsCoprime (g i) (g j)) :=
    fun i _ j _ hij => Polynomial.pairwise_coprime_X_sub_C halfPt_injective hij
  have hgi : ∀ c ∈ S, gi c * algebraMap K[X] (RatFunc K) (g c) = 1 :=
    fun c hc => inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (hg c hc).ne_zero)
  obtain ⟨q, r, hr, heq⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    p hg hgg (fun _ => m) hgi
  have hrC (c : ℤ) (hc : c ∈ S) (k : Fin m) : r c k = C ((r c k).coeff 0) := by
    apply Polynomial.eq_C_of_natDegree_eq_zero
    by_cases hz : r c k = 0
    · simp [hz]
    · have h := hr c hc k
      rw [show (g c).degree = 1 by exact Polynomial.degree_X_sub_C _] at h
      change (r c k).degree < (1 : ℕ) at h
      have hn := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr h
      omega
  let e : ℤ → Fin m → K := fun c k => (r c k).coeff 0
  have heq' : rf p / rf (hprod S ^ m) =
      rf q + ∑ c ∈ S, ∑ k : Fin m, e c k • pole (halfPt c : K) (k.val + 1) := by
    convert heq using 1
    · simp [gi, g, hprod, rf, div_eq_mul_inv, map_prod, Finset.prod_pow, inv_pow]
    · congr 1
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro k _
      rw [hrC c hc k, RatFunc.smul_eq_C_mul]
      rfl
  have hf := isProperRational_fraction p (hprod S ^ m)
    (pow_ne_zero _ (hprod_monic S).ne_zero) hp
  have hs : IsProperRational (∑ c ∈ S, ∑ k : Fin m, e c k • pole (halfPt c : K) (k.val + 1)) := by
    apply IsProperRational.sum
    intro c _
    apply IsProperRational.sum
    intro k _
    exact (isProperRational_pole (halfPt c : K) (k.val + 1) (by omega)).smul (e c k)
  have hq : q = 0 := by
    apply (isProperRational_polynomial_iff q).mp
    convert hf.sub hs using 1
    rw [heq', add_sub_cancel_right]
  exact ⟨e, by simpa [hq] using heq'⟩

theorem half_partialFractions_dvd (S : Finset ℤ) (m : ℕ) (p q : K[X]) (hq : q ≠ 0)
    (hdvd : q ∣ hprod S ^ m) (hdeg : p.natDegree < q.natDegree) :
    ∃ e : ℤ → Fin m → K,
      rf p / rf q = ∑ c ∈ S, ∑ k : Fin m, e c k • pole (halfPt c : K) (k.val + 1) := by
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact pow_ne_zero m (hprod_monic (K := K) S).ne_zero hr
  have hdeg' : (p * r).natDegree < (hprod (K := K) S ^ m).natDegree := by
    by_cases hp : p = 0
    · simp only [hp, zero_mul, natDegree_zero]
      rw [hr, Polynomial.natDegree_mul hq hr0]
      omega
    rw [hr, Polynomial.natDegree_mul hp hr0, Polynomial.natDegree_mul hq hr0]
    omega
  obtain ⟨e, he⟩ := half_partialFractions S m (p * r) hdeg'
  refine ⟨e, ?_⟩
  rw [← he, hr]
  have hr' : rf r ≠ 0 := RatFunc.algebraMap_ne_zero hr0
  simp only [rf, map_mul]
  rw [mul_div_mul_right _ _ hr']

def sC (c : ℤ) (m : ℕ) : K := (-1 : K) ^ (c.natAbs + 1) * 2 ^ (2 * m) * ((2 * m - 1).choose 4 : K)

def tR (b : ℕ) (c : ℤ) (l : ℕ) : K :=
  (-1 : K) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : K) *
    partialBeta ((b : ℤ) - c).toNat (l + 4)

theorem coeffAt_halfPole (c c' : ℤ) (k l : ℕ) (hl : 0 < l) :
    coeffAt (halfPt c' : K) (-(l : ℤ)) (pole (halfPt c) k) = if c' = c ∧ l = k then 1 else 0 := by
  rw [coeffAt_pole_neg _ _ _ _ hl]
  simp only [halfPt_injective.eq_iff]

theorem cObs_pole (b m : ℕ) (hm : 3 ≤ m) (c : ℤ) (k : ℕ) :
    cObs b m (pole (halfPt c : K) k) =
      if c ∈ Finset.Ico (-(b : ℤ)) b ∧ k = 2 * m - 4 then sC c m else 0 := by
  simp only [cObs, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [coeffAt_halfPole c _ k (2 * m - 4) (by omega)]
  by_cases hc : c ∈ Finset.Ico (-(b : ℤ)) b
  · rw [Finset.sum_eq_single c]
    · by_cases hk : k = 2 * m - 4
      · simp [hc, hk, sC]
      · simp [hk, Ne.symm hk]
    · intro c' _ hc'
      simp [hc']
    · intro h; exact absurd hc h
  · rw [Finset.sum_eq_zero]
    · simp [hc]
    · intro c' hc'
      have : c' ≠ c := fun h => hc (h ▸ hc')
      simp [this]

theorem rObs_pole (b : ℕ) (c : ℤ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 34) :
    rObs b (pole (halfPt c : K) k) =
      if c ∈ Finset.Ico (-(b : ℤ)) b then -tR b c k else 0 := by
  simp only [rObs, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hinner : ∀ c' : ℤ, (∑ l ∈ Finset.Icc 1 34, ((-1 : K) ^ (c'.natAbs + 1) * 2 ^ (l + 4) *
      ((l + 3).choose 4 : K) * partialBeta ((b : ℤ) - c').toNat (l + 4)) *
        coeffAt (halfPt c' : K) (-(l : ℤ)) (pole (halfPt c) k)) =
      if c' = c then tR b c' k else 0 := by
    intro c'
    rw [Finset.sum_eq_single k]
    · rw [coeffAt_halfPole c c' k k (by omega)]
      by_cases h : c' = c
      · simp [h, tR]
      · simp [h]
    · intro l hl hlk
      rw [coeffAt_halfPole c c' k l (by simp only [Finset.mem_Icc] at hl; omega)]
      simp [hlk]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) h
  simp_rw [hinner]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

theorem neg_one_pow_natAbs_pred (c : ℤ) :
    (-1 : K) ^ ((c - 1).natAbs) = -(-1 : K) ^ (c.natAbs) := by
  rcases le_or_gt 1 c with h | h
  · have e : (c - 1).natAbs + 1 = c.natAbs := by omega
    rw [← e, pow_succ]; ring
  · have e : c.natAbs + 1 = (c - 1).natAbs := by omega
    rw [← e, pow_succ]; ring

theorem neg_one_pow_natAbs_window (b : ℕ) (c : ℤ) (hc : c ≤ b) :
    (-1 : K) ^ (c.natAbs) * (-1 : K) ^ (((b : ℤ) - c).toNat) = (-1 : K) ^ b := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, c.natAbs + ((b : ℤ) - c).toNat = b + 2 * t :=
    ⟨if 0 ≤ c then 0 else c.natAbs, by split_ifs <;> omega⟩
  rw [← pow_add, ht, pow_add, pow_mul]
  simp

theorem partialBeta_succ (n s : ℕ) :
    partialBeta (K := K) (n + 1) s - partialBeta n s = (-1 : K) ^ n / (2 * (n : K) + 1) ^ s := by
  simp [partialBeta, Finset.sum_range_succ]

theorem coeffAt_halfPole_four (b : ℕ) (c : ℤ) (hc : c ≤ b) (k : ℕ) :
    coeffAt ((b : K) + 1) 4 (pole (halfPt c : K) k) =
      ((k + 3).choose 4 : K) * 2 ^ (k + 4) / (2 * ((((b : ℤ) - c).toNat : ℕ) : K) + 1) ^ (k + 4) := by
  have hne : ((b : K) + 1) ≠ halfPt c := by
    intro h
    have := halfPt_ne_int (K := K) c ((b : ℤ) + 1)
    push_cast at this
    exact this h.symm
  have h := coeffAt_pole_four_mul (halfPt c : K) ((b : K) + 1) k hne
  have hd : ((b : K) + 1 - halfPt c) = (2 * ((((b : ℤ) - c).toNat : ℕ) : K) + 1) / 2 := by
    have e : ((((b : ℤ) - c).toNat : ℕ) : ℤ) = (b : ℤ) - c := Int.toNat_of_nonneg (by omega)
    have e' : ((((b : ℤ) - c).toNat : ℕ) : K) = (b : K) - c := by
      have := congrArg (fun z : ℤ => (z : K)) e
      push_cast at this
      exact this
    rw [e', halfPt]
    ring
  rw [hd] at h
  have hpos : (2 * ((((b : ℤ) - c).toNat : ℕ) : K) + 1) ≠ 0 := by
    have : (2 * ((((b : ℤ) - c).toNat : ℕ)) + 1 : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  rw [div_pow] at h
  field_simp at h ⊢
  linear_combination h

theorem cObs_pair (b m : ℕ) (hm : 3 ≤ m) (c : ℤ) (hc : c ∈ Finset.Ico (1 - (b : ℤ)) b) (k : ℕ) :
    cObs b m (pole (halfPt c : K) k + ratShift 1 (pole (halfPt c) k)) = 0 := by
  rw [pole_shift, show (halfPt c : K) - 1 = halfPt (c - 1) by simp [halfPt]; ring, map_add,
    cObs_pole b m hm, cObs_pole b m hm]
  simp only [Finset.mem_Ico] at hc
  have h1 : c ∈ Finset.Ico (-(b : ℤ)) b := by simp only [Finset.mem_Ico]; omega
  have h2 : c - 1 ∈ Finset.Ico (-(b : ℤ)) b := by simp only [Finset.mem_Ico]; omega
  simp only [h1, h2, true_and]
  split_ifs
  · simp only [sC, pow_succ, neg_one_pow_natAbs_pred]
    ring
  · ring

theorem rObs_pair (b : ℕ) (c : ℤ) (hc : c ∈ Finset.Ico (1 - (b : ℤ)) b) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 34) :
    rObs b (pole (halfPt c : K) k + ratShift 1 (pole (halfPt c) k)) =
      (-1 : K) ^ (b + 1) * coeffAt ((b : K) + 1) 4 (pole (halfPt c) k) := by
  rw [pole_shift, show (halfPt c : K) - 1 = halfPt (c - 1) by simp [halfPt]; ring, map_add,
    rObs_pole b _ k hk1 hk2, rObs_pole b _ k hk1 hk2]
  simp only [Finset.mem_Ico] at hc
  have h1 : c ∈ Finset.Ico (-(b : ℤ)) b := by simp only [Finset.mem_Ico]; omega
  have h2 : c - 1 ∈ Finset.Ico (-(b : ℤ)) b := by simp only [Finset.mem_Ico]; omega
  rw [ite_eq_left h1, ite_eq_left h2, coeffAt_halfPole_four b c (by omega) k]
  have hn : ((b : ℤ) - (c - 1)).toNat = ((b : ℤ) - c).toNat + 1 := by omega
  simp only [tR, hn]
  have hps := partialBeta_succ (K := K) (((b : ℤ) - c).toNat) (k + 4)
  have hsg := neg_one_pow_natAbs_window (K := K) b c (by omega)
  have hP : partialBeta (K := K) (((b : ℤ) - c).toNat + 1) (k + 4) =
      partialBeta (((b : ℤ) - c).toNat) (k + 4) +
        (-1 : K) ^ (((b : ℤ) - c).toNat) / (2 * ((((b : ℤ) - c).toNat : ℕ) : K) + 1) ^ (k + 4) := by
    rw [← hps]; ring
  rw [hP, pow_succ (-1 : K) (c - 1).natAbs, neg_one_pow_natAbs_pred, pow_succ (-1 : K) c.natAbs,
    pow_succ (-1 : K) b, ← hsg]
  ring

theorem cObs_window (b m : ℕ) (hm : 3 ≤ m) (c : ℤ) (hc : c ∈ Finset.Ico (-(b : ℤ)) b) (k : ℕ) :
    cObs (b + 1) m (pole (halfPt c : K) k) = cObs b m (pole (halfPt c) k) := by
  rw [cObs_pole _ m hm, cObs_pole _ m hm]
  have h1 : c ∈ Finset.Ico (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Ico] at hc ⊢; push_cast; omega
  simp only [h1, hc, true_and]

theorem rObs_window (b : ℕ) (c : ℤ) (hc : c ∈ Finset.Ico (-(b : ℤ)) b) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 34) :
    rObs (b + 1) (pole (halfPt c : K) k) - rObs b (pole (halfPt c) k) =
      (-1 : K) ^ b * coeffAt ((b : K) + 1) 4 (pole (halfPt c) k) := by
  rw [rObs_pole _ _ k hk1 hk2, rObs_pole _ _ k hk1 hk2]
  have h1 : c ∈ Finset.Ico (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) := by
    simp only [Finset.mem_Ico] at hc ⊢; push_cast; omega
  simp only [Finset.mem_Ico] at hc
  rw [ite_eq_left h1, ite_eq_left (by simp only [Finset.mem_Ico]; omega),
    coeffAt_halfPole_four b c (by omega) k]
  have hn : (((b + 1 : ℕ) : ℤ) - c).toNat = ((b : ℤ) - c).toNat + 1 := by push_cast; omega
  simp only [tR, hn]
  have hps := partialBeta_succ (K := K) (((b : ℤ) - c).toNat) (k + 4)
  have hsg := neg_one_pow_natAbs_window (K := K) b c (by omega)
  have hP : partialBeta (K := K) (((b : ℤ) - c).toNat + 1) (k + 4) =
      partialBeta (((b : ℤ) - c).toNat) (k + 4) +
        (-1 : K) ^ (((b : ℤ) - c).toNat) / (2 * ((((b : ℤ) - c).toNat : ℕ) : K) + 1) ^ (k + 4) := by
    rw [← hps]; ring
  rw [hP, pow_succ (-1 : K) c.natAbs, ← hsg]
  ring

def pfSum (S : Finset ℤ) (e : ℤ → Fin 34 → K) : RatFunc K :=
  ∑ c ∈ S, ∑ k : Fin 34, e c k • pole (halfPt c : K) (k.val + 1)

theorem cObs_telescope (b m : ℕ) (hm : 3 ≤ m) (e : ℤ → Fin 34 → K) :
    cObs b m (pfSum (Finset.Ico (1 - (b : ℤ)) b) e +
      ratShift 1 (pfSum (Finset.Ico (1 - (b : ℤ)) b) e)) = 0 := by
  let L : RatFunc K →ₗ[K] K := (cObs b m).comp (LinearMap.id + (ratShift (1 : K)).toLinearMap)
  change L (pfSum (Finset.Ico (1 - (b : ℤ)) b) e) = 0
  rw [pfSum, map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul]
  have h : L (pole (halfPt c) (k.val + 1)) = 0 := cObs_pair b m hm c hc (k.val + 1)
  rw [h, smul_zero]

theorem rObs_telescope (b : ℕ) (e : ℤ → Fin 34 → K) :
    rObs b (pfSum (Finset.Ico (1 - (b : ℤ)) b) e +
      ratShift 1 (pfSum (Finset.Ico (1 - (b : ℤ)) b) e)) =
      (-1 : K) ^ (b + 1) * coeffAt ((b : K) + 1) 4 (pfSum (Finset.Ico (1 - (b : ℤ)) b) e) := by
  let L : RatFunc K →ₗ[K] K := (rObs b).comp (LinearMap.id + (ratShift (1 : K)).toLinearMap) -
    (-1 : K) ^ (b + 1) • coeffAt ((b : K) + 1) 4
  have hL : L (pfSum (Finset.Ico (1 - (b : ℤ)) b) e) = 0 := by
    rw [pfSum, map_sum]
    apply Finset.sum_eq_zero
    intro c hc
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_smul]
    have h : L (pole (halfPt c) (k.val + 1)) = 0 := by
      change rObs b (pole (halfPt c : K) (k.val + 1) + ratShift 1 (pole (halfPt c) (k.val + 1))) -
        (-1 : K) ^ (b + 1) * coeffAt ((b : K) + 1) 4 (pole (halfPt c) (k.val + 1)) = 0
      rw [rObs_pair b c hc (k.val + 1) (by omega) (by omega), sub_self]
    rw [h, smul_zero]
  have h2 : L (pfSum (Finset.Ico (1 - (b : ℤ)) b) e) =
      rObs b (pfSum (Finset.Ico (1 - (b : ℤ)) b) e + ratShift 1 (pfSum (Finset.Ico (1 - (b : ℤ)) b) e)) -
        (-1 : K) ^ (b + 1) * coeffAt ((b : K) + 1) 4 (pfSum (Finset.Ico (1 - (b : ℤ)) b) e) := rfl
  rw [h2] at hL
  exact sub_eq_zero.mp hL

theorem cObs_window_sum (b m : ℕ) (hm : 3 ≤ m) (e : ℤ → Fin 34 → K) :
    cObs (b + 1) m (pfSum (Finset.Ico (-(b : ℤ)) b) e) = cObs b m (pfSum (Finset.Ico (-(b : ℤ)) b) e) := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  rw [pfSum, map_sum]
  apply Finset.sum_eq_zero
  intro c hc
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul, LinearMap.sub_apply, cObs_window b m hm c hc, sub_self, smul_zero]

theorem rObs_window_sum (b : ℕ) (e : ℤ → Fin 34 → K) :
    rObs (b + 1) (pfSum (Finset.Ico (-(b : ℤ)) b) e) - rObs b (pfSum (Finset.Ico (-(b : ℤ)) b) e) =
      (-1 : K) ^ b * coeffAt ((b : K) + 1) 4 (pfSum (Finset.Ico (-(b : ℤ)) b) e) := by
  let L : RatFunc K →ₗ[K] K := rObs (b + 1) - rObs b - (-1 : K) ^ b • coeffAt ((b : K) + 1) 4
  have hL : L (pfSum (Finset.Ico (-(b : ℤ)) b) e) = 0 := by
    rw [pfSum, map_sum]
    apply Finset.sum_eq_zero
    intro c hc
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_smul]
    have h : L (pole (halfPt c) (k.val + 1)) = 0 := by
      change rObs (b + 1) (pole (halfPt c : K) (k.val + 1)) - rObs b (pole (halfPt c) (k.val + 1)) -
        (-1 : K) ^ b * coeffAt ((b : K) + 1) 4 (pole (halfPt c) (k.val + 1)) = 0
      rw [rObs_window b c hc (k.val + 1) (by omega) (by omega), sub_self]
    rw [h, smul_zero]
  have h2 : L (pfSum (Finset.Ico (-(b : ℤ)) b) e) =
      rObs (b + 1) (pfSum (Finset.Ico (-(b : ℤ)) b) e) - rObs b (pfSum (Finset.Ico (-(b : ℤ)) b) e) -
        (-1 : K) ^ b * coeffAt ((b : K) + 1) 4 (pfSum (Finset.Ico (-(b : ℤ)) b) e) := rfl
  rw [h2] at hL
  exact sub_eq_zero.mp hL

end Beta38.Rank.IN
