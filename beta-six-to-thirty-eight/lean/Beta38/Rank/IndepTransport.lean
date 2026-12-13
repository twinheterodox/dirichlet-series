module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepTransport.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepPearson

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38 Beta38.Rank

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

def shiftedInitialMoments (L : K[X] →ₗ[K] K) (a : K) : Fin 20 → K :=
  fun j => L ((X - C a) * X ^ j.val)

theorem linear_recurrence_monomials (L : K[X] →ₗ[K] K) (a : K) (d : ℕ)
    (h : ∀ k < d, L ((X - C a) * X ^ k) = 0) :
    ∀ j ≤ d, L (X ^ j) = a ^ j * L 1 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
      have hr := h j (by omega)
      have heq : ((X - C a) * X ^ j : K[X]) = X ^ (j + 1) - a • X ^ j := by
        rw [Polynomial.smul_eq_C_mul, pow_succ]
        ring
      rw [heq, map_sub, map_smul, smul_eq_mul] at hr
      rw [sub_eq_zero.mp hr, ih (by omega), pow_succ]
      ring

theorem linear_recurrence_evaluation (L : K[X] →ₗ[K] K) (a : K) (d : ℕ)
    (h : ∀ k < d, L ((X - C a) * X ^ k) = 0) (f : K[X]) (hf : f.natDegree ≤ d) :
    L f = f.eval a * L 1 := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  rw [map_sum, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    linear_recurrence_monomials L a d h j (by have := Finset.mem_range.mp hj; omega)]
  ring

theorem shifted_initial_zero_implies_initial_zero (L : K[X] →ₗ[K] K)
    (p : K[X]) (hp : p.natDegree ≤ 20) (a : K) (hpa : p.eval a ≠ 0)
    (hLp : L p = 0) (hshift : shiftedInitialMoments L a = 0) : initialMoments L = 0 := by
  have hrec : ∀ k < 20, L ((X - C a) * X ^ k) = 0 := by
    intro k hk
    exact congrFun hshift ⟨k, hk⟩
  have htop := linear_recurrence_evaluation L a 20 hrec p hp
  have hL1 : L 1 = 0 := (mul_eq_zero.mp (htop.symm.trans hLp)).resolve_left hpa
  funext j
  change L (X ^ j.val) = 0
  rw [linear_recurrence_monomials L a 20 hrec j.val (by omega), hL1, mul_zero]

theorem functional_relation_forces_top_zero (L : K[X] →ₗ[K] K) (p : K[X]) (d : ℕ)
    (hp : p.natDegree = d) (hlc : p.leadingCoeff ≠ 0) (hLp : L p = 0)
    (hinit : ∀ j < d, L (X ^ j) = 0) : L (X ^ d) = 0 := by
  have h := hLp
  rw [p.as_sum_range_C_mul_X_pow, map_sum, hp, Finset.sum_range_succ] at h
  have hlow : (∑ j ∈ Finset.range d, L (C (p.coeff j) * X ^ j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Polynomial.smul_eq_C_mul, map_smul, hinit j (Finset.mem_range.mp hj), smul_zero]
  rw [hlow, zero_add, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at h
  have hcoeff : p.coeff d = p.leadingCoeff := hp ▸ Polynomial.coeff_natDegree
  rw [hcoeff] at h
  exact (mul_eq_zero.mp h).resolve_left hlc

theorem initial_zero_implies_shifted_initial_zero (L : K[X] →ₗ[K] K)
    (p : K[X]) (hp : p.natDegree = 20) (a : K) (hLp : L p = 0)
    (hinit : initialMoments L = 0) : shiftedInitialMoments L a = 0 := by
  have hz : ∀ j < 20, L (X ^ j) = 0 := by
    intro j hj
    exact congrFun hinit ⟨j, hj⟩
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (by intro hp0; simp [hp0] at hp)
  have htop := functional_relation_forces_top_zero L p 20 hp hlc hLp hz
  funext j
  change L ((X - C a) * X ^ j.val) = 0
  have hnext : L (X ^ (j.val + 1)) = 0 := by
    by_cases hj : j.val + 1 < 20
    · exact hz _ hj
    · have heq : j.val + 1 = 20 := by omega
      rwa [heq]
  have heq : ((X - C a) * X ^ j.val : K[X]) = X ^ (j.val + 1) - a • X ^ j.val := by
    rw [Polynomial.smul_eq_C_mul, pow_succ]
    ring
  rw [heq, map_sub, map_smul, hnext, hz j.val j.isLt, smul_zero, sub_self]

theorem initialMoments_sum {ι : Type*} [Fintype ι] (L : ι → K[X] →ₗ[K] K) (c : ι → K) :
    initialMoments (∑ i, c i • L i) = ∑ i, c i • initialMoments (L i) := by
  ext j
  simp [initialMoments]

theorem shiftedInitialMoments_sum {ι : Type*} [Fintype ι]
    (L : ι → K[X] →ₗ[K] K) (c : ι → K) (a : K) :
    shiftedInitialMoments (∑ i, c i • L i) a = ∑ i, c i • shiftedInitialMoments (L i) a := by
  ext j
  simp [shiftedInitialMoments]

theorem endpoint_initial_independence_iff {ι : Type*} [Fintype ι]
    (L : ι → K[X] →ₗ[K] K) (p : K[X]) (hp : p.natDegree = 20)
    (a : K) (hpa : p.eval a ≠ 0) (hLp : ∀ i, L i p = 0) :
    LinearIndependent K (fun i => shiftedInitialMoments (L i) a) ↔
      LinearIndependent K (fun i => initialMoments (L i)) := by
  classical
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro hi c hc j
    apply hi c ?_ j
    rw [← shiftedInitialMoments_sum]
    apply initial_zero_implies_shifted_initial_zero (∑ i, c i • L i) p hp a
    · simp [hLp]
    · rwa [initialMoments_sum]
  · intro hi c hc j
    apply hi c ?_ j
    rw [← initialMoments_sum]
    apply shifted_initial_zero_implies_initial_zero (∑ i, c i • L i) p hp.le a hpa
    · simp [hLp]
    · rwa [shiftedInitialMoments_sum]

theorem BG_monic (b j : ℕ) (a : Fin 34 → ℕ) : (BG (K := K) b j a).Monic := by
  unfold BG
  refine ((((monic_X.mul (monic_X_add_C 1)).mul ((monic_X_add_C _).pow _)).mul
    ((monic_X_add_C _).pow _)).mul (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)))
  -- `X + 1` is `X + C 1`

theorem BG_natDegree (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) : (BG (K := K) b j a).natDegree = 41 := by
  have m1 : (X * (X + 1) : K[X]).Monic := monic_X.mul (by simpa using monic_X_add_C (1 : K))
  have m2 : ((X + C (2 * (b : K) + 2)) ^ (5 - j) : K[X]).Monic := (monic_X_add_C _).pow _
  have m3 : ((X + C (2 * (b : K) + 4)) ^ j : K[X]).Monic := (monic_X_add_C _).pow _
  have m4 : (∏ i, (X - C (2 * (a i : K) - 1)) : K[X]).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  unfold BG
  rw [((m1.mul m2).mul m3).natDegree_mul m4, (m1.mul m2).natDegree_mul m3, m1.natDegree_mul m2,
    monic_X.natDegree_mul (by simpa using monic_X_add_C (1 : K)),
    natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X, natDegree_pow, natDegree_X_add_C, natDegree_X_sub_C, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : (X + 1 : K[X]).natDegree = 1 := by simp
  rw [this]
  omega

theorem pearsonOp_one_coeff (B : K[X]) (k : ℕ) :
    (pearsonOp B 1).coeff k = 2 * B.coeff (2 * k + 1) := by
  change ((2 : K) • oddCompress (B * (1 : K[X]).comp ((X + 1) ^ 2))).coeff k = _
  rw [AddMonoidAlgebra.coeff_smul_apply, oddCompress_coeff, Polynomial.one_comp, mul_one, smul_eq_mul]

theorem relG_natDegree (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) :
    (relG (K := K) b j a).natDegree = 20 := by
  have hB := BG_natDegree (K := K) b j a hj
  have hm := BG_monic (K := K) b j a
  have hP : (pearsonOp (BG (K := K) b j a) 1).natDegree = 20 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [pearsonOp_one_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [hB]; omega), mul_zero]
    · rw [pearsonOp_one_coeff, show 2 * 20 + 1 = 41 by rfl, ← hB, hm.coeff_natDegree]
      norm_num
  rw [relG, Polynomial.natDegree_comp, hP, Polynomial.natDegree_C_mul_X _ (by norm_num)]

theorem BG_eval (b j : ℕ) (a : Fin 34 → ℕ) (z : K) :
    (BG (K := K) b j a).eval z = z * (z + 1) * (z + 2 * b + 2) ^ (5 - j) * (z + 2 * b + 4) ^ j *
      ∏ i, (z - (2 * (a i : K) - 1)) := by
  simp only [BG, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_prod, eval_sub]
  ring

theorem relG_eval (b j : ℕ) (a : Fin 34 → ℕ) (y : K) :
    (relG (K := K) b j a).eval y = (pearsonOp (BG b j a) 1).eval (4 * y) := by
  rw [relG, eval_comp]
  simp

theorem int_cast_ne_zero_of (n : ℤ) (h : n ≠ 0) : (n : K) ≠ 0 := Int.cast_ne_zero.mpr h

theorem relG_endpoint_a (b : ℕ) (a : Fin 34 → ℕ) (i : Fin 34) (hai : 1 ≤ a i) (ha : ∀ k, 1 ≤ a k) :
    (relG (K := K) b 0 (Function.update a i (a i + 1))).eval (((a i : K) + 1 / 2) ^ 2) ≠ 0 := by
  set a' := Function.update a i (a i + 1) with ha'
  set z : K := 2 * (a i : K) + 1 with hz
  have h4 : 4 * ((a i : K) + 1 / 2) ^ 2 = z ^ 2 := by rw [hz]; ring
  rw [relG_eval, h4]
  have hid := pearsonOp_eval_identity (BG (K := K) b 0 a') 1 z
  simp only [eval_one, mul_one] at hid
  have hzero : (BG (K := K) b 0 a').eval z = 0 := by
    rw [BG_eval]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ha', Function.update_self, hz]
    push_cast
    ring
  have hz0 : z ≠ 0 := by
    rw [hz]; exact_mod_cast (show (2 * a i + 1 : ℕ) ≠ 0 by omega)
  have hneg : (BG (K := K) b 0 a').eval (-z) ≠ 0 := by
    rw [BG_eval]
    have hk : ∀ k, (-z - (2 * (a' k : K) - 1)) ≠ 0 := by
      intro k
      have hk1 : 1 ≤ a' k := by
        rw [ha']; by_cases hki : k = i
        · subst hki; simp
        · simp [hki, ha k]
      have e : (-z - (2 * (a' k : K) - 1)) = (((-(2 * (a i : ℤ)) - 2 * (a' k : ℤ)) : ℤ) : K) := by
        rw [hz]; push_cast; ring
      rw [e]
      apply int_cast_ne_zero_of
      omega
    have e1 : (-z + 1) = (((-(2 * (a i : ℤ))) : ℤ) : K) := by rw [hz]; push_cast; ring
    have e2 : (-z + 2 * (b : K) + 2) = ((2 * (b : ℤ) + 1 - 2 * (a i : ℤ) : ℤ) : K) := by
      rw [hz]; push_cast; ring
    rw [e1, e2]
    simp only [pow_zero, mul_one, Nat.sub_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz0) ?_) ?_) ?_
    · exact int_cast_ne_zero_of _ (by omega)
    · exact pow_ne_zero _ (int_cast_ne_zero_of _ (by omega))
    · exact Finset.prod_ne_zero_iff.mpr (fun k _ => hk k)
  intro h0
  rw [h0, mul_zero, hzero, zero_sub] at hid
  exact hneg (neg_eq_zero.mp hid.symm)

theorem relG_endpoint_b (b j : ℕ) (a : Fin 34 → ℕ) (hj : j < 5) (_hab : ∀ k, a k ≤ b) :
    (relG (K := K) b j a).eval (((b : K) + 1) ^ 2) ≠ 0 := by
  set z : K := 2 * (b : K) + 2 with hz
  have h4 : 4 * ((b : K) + 1) ^ 2 = z ^ 2 := by rw [hz]; ring
  rw [relG_eval, h4]
  have hid := pearsonOp_eval_identity (BG (K := K) b j a) 1 z
  simp only [eval_one, mul_one] at hid
  have hzero : (BG (K := K) b j a).eval (-z) = 0 := by
    rw [BG_eval]
    have : (-z + 2 * (b : K) + 2) = 0 := by rw [hz]; ring
    rw [this, zero_pow (by omega)]
    ring
  have hz0 : z ≠ 0 := by rw [hz]; exact_mod_cast (show (2 * b + 2 : ℕ) ≠ 0 by omega)
  have hpos : (BG (K := K) b j a).eval z ≠ 0 := by
    rw [BG_eval]
    have hk : ∀ k, (z - (2 * (a k : K) - 1)) ≠ 0 := by
      intro k
      have e : (z - (2 * (a k : K) - 1)) = (((2 * (b : ℤ) + 3 - 2 * (a k : ℤ)) : ℤ) : K) := by
        rw [hz]; push_cast; ring
      rw [e]; apply int_cast_ne_zero_of; omega
    have e1 : (z + 1) = (((2 * (b : ℤ) + 3) : ℤ) : K) := by rw [hz]; push_cast; ring
    have e2 : (z + 2 * (b : K) + 2) = (((4 * (b : ℤ) + 4) : ℤ) : K) := by rw [hz]; push_cast; ring
    have e3 : (z + 2 * (b : K) + 4) = (((4 * (b : ℤ) + 6) : ℤ) : K) := by rw [hz]; push_cast; ring
    rw [e1, e2, e3]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 ?_) ?_) ?_) ?_
    · exact int_cast_ne_zero_of _ (by omega)
    · exact pow_ne_zero _ (int_cast_ne_zero_of _ (by omega))
    · exact pow_ne_zero _ (int_cast_ne_zero_of _ (by omega))
    · exact Finset.prod_ne_zero_iff.mpr (fun k _ => hk k)
  intro h0
  rw [h0, mul_zero, hzero, sub_zero] at hid
  exact hpos hid.symm

theorem Dhpoly_succ (a : ℕ) : Dhpoly (K := K) (a + 1) = Dhpoly a * (X ^ 2 - C (((a : K) + 1 / 2) ^ 2)) := by
  rw [Dhpoly, Finset.prod_range_succ, Dhpoly]

theorem Dpoly_succ (b : ℕ) : Dpoly (K := K) (b + 1) = Dpoly b * (X ^ 2 - C (((b : K) + 1) ^ 2)) := by
  have e : Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) =
      insert (-(b : ℤ) - 1) (insert ((b : ℤ) + 1) (Finset.Icc (-(b : ℤ)) b)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : (-(b : ℤ) - 1) ∉ insert ((b : ℤ) + 1) (Finset.Icc (-(b : ℤ)) b) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : ((b : ℤ) + 1) ∉ Finset.Icc (-(b : ℤ)) b := by
    simp only [Finset.mem_Icc]; omega
  rw [Dpoly, e, Finset.prod_insert h1, Finset.prod_insert h2, Dpoly]
  have h3 : (X + C (((-(b : ℤ) - 1 : ℤ)) : K)) * (X + C ((((b : ℤ) + 1 : ℤ)) : K)) =
      X ^ 2 - C (((b : K) + 1) ^ 2) := by
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, map_sub, map_neg,
      map_add, map_pow, map_one]
    ring
  rw [← mul_assoc, h3]
  ring

theorem comp_sq_mul (y : K) (P : K[X]) :
    ((X - C y) * P).comp (X ^ 2) = (X ^ 2 - C y) * P.comp (X ^ 2) := by
  simp [mul_comp, sub_comp, X_comp, C_comp]

theorem denG_update (a : Fin 34 → ℕ) (i : Fin 34) :
    denG (K := K) (Function.update a i (a i + 1)) = denG a * (X ^ 2 - C (((a i : K) + 1 / 2) ^ 2)) := by
  unfold denG
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => Dhpoly (K := K) (a k)) (Finset.mem_univ i),
    Function.update_self, Dhpoly_succ]
  have : ∏ k ∈ Finset.univ.erase i, Dhpoly (K := K) (Function.update a i (a i + 1) k) =
      ∏ k ∈ Finset.univ.erase i, Dhpoly (K := K) (a k) :=
    Finset.prod_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [this]
  ring

theorem rf_sq_sub_ne_zero (y : K) : (algebraMap K[X] (RatFunc K) (X ^ 2 - C y)) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
  exact (monic_X_pow_sub_C y (by norm_num)).ne_zero

theorem testG_stepA (b : ℕ) (a : Fin 34 → ℕ) (i : Fin 34) (P : K[X]) :
    testG b 0 (Function.update a i (a i + 1)) ((X - C (((a i : K) + 1 / 2) ^ 2)) * P) = testG b 0 a P := by
  change algebraMap K[X] (RatFunc K) (numG b 0 * ((X - C (((a i : K) + 1 / 2) ^ 2)) * P).comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denG (Function.update a i (a i + 1))) =
    algebraMap K[X] (RatFunc K) (numG b 0 * P.comp (X ^ 2)) / algebraMap K[X] (RatFunc K) (denG a)
  rw [comp_sq_mul, denG_update,
    show numG (K := K) b 0 * ((X ^ 2 - C (((a i : K) + 1 / 2) ^ 2)) * P.comp (X ^ 2)) =
      (X ^ 2 - C (((a i : K) + 1 / 2) ^ 2)) * (numG b 0 * P.comp (X ^ 2)) by ring,
    map_mul, map_mul]
  rw [map_mul, mul_comm (algebraMap K[X] (RatFunc K) (denG a)),
    mul_div_mul_left _ _ (rf_sq_sub_ne_zero _)]

theorem numG_succ (b j : ℕ) (hj : j < 5) :
    numG (K := K) b (j + 1) = numG b j * (X ^ 2 - C (((b : K) + 1) ^ 2)) := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t, 5 - j = t + 1 ∧ 5 - (j + 1) = t := ⟨4 - j, by omega, by omega⟩
  rw [numG, numG, ht1, ht2, pow_succ, pow_succ, Dpoly_succ]
  ring

theorem testG_stepB (b j : ℕ) (a : Fin 34 → ℕ) (hj : j < 5) (P : K[X]) :
    testG b (j + 1) a P = testG b j a ((X - C (((b : K) + 1) ^ 2)) * P) := by
  change algebraMap K[X] (RatFunc K) (numG b (j + 1) * P.comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denG a) =
    algebraMap K[X] (RatFunc K) (numG b j * ((X - C (((b : K) + 1) ^ 2)) * P).comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denG a)
  rw [comp_sq_mul, numG_succ b j hj, mul_assoc]

theorem admissible_update (b j : ℕ) (a : Fin 34 → ℕ) (i : Fin 34) (ha : Admissible b j a) (hi : a i < b) :
    Admissible b j (Function.update a i (a i + 1)) := by
  obtain ⟨hj, hb, hs⟩ := ha
  have hle : ∀ k, a k ≤ Function.update a i (a i + 1) k := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  refine ⟨hj, fun k => ?_, hs.trans (Finset.sum_le_sum fun k _ => hle k)⟩
  by_cases hk : k = i
  · rw [hk, Function.update_self]; have := hb i; omega
  · rw [Function.update_of_ne hk]; exact hb k

theorem stepA_gen (b : ℕ) (a : Fin 34 → ℕ) (i : Fin 34) (h : Admissible b 0 a) (hi : a i < b) :
    LinearIndependent K (momVec (K := K) b 0 (Function.update a i (a i + 1))) ↔
      LinearIndependent K (momVec (K := K) b 0 a) := by
  have h' := admissible_update b 0 a i h hi
  have hshift : momVec (K := K) b 0 a = fun r => shiftedInitialMoments
      ((obsFam b r).comp (testG b 0 (Function.update a i (a i + 1)))) (((a i : K) + 1 / 2) ^ 2) := by
    funext r k
    simp only [momVec, initialMoments, shiftedInitialMoments, LinearMap.comp_apply]
    rw [testG_stepA]
  rw [hshift]
  exact (endpoint_initial_independence_iff
    (fun r => (obsFam b r).comp (testG b 0 (Function.update a i (a i + 1))))
    (relG b 0 (Function.update a i (a i + 1))) (relG_natDegree _ _ _ (by norm_num)) _
    (relG_endpoint_a b a i (h.2.1 i).1 (fun k => (h.2.1 k).1))
    (fun r => pearson_gen b 0 _ h' r)).symm

theorem stepB_gen (b j : ℕ) (a : Fin 34 → ℕ) (hj : j < 5) (h : Admissible b (j + 1) a) :
    LinearIndependent K (momVec (K := K) b (j + 1) a) ↔ LinearIndependent K (momVec (K := K) b j a) := by
  have h' : Admissible b j a := ⟨by omega, h.2.1, by have := h.2.2; omega⟩
  have hshift : momVec (K := K) b (j + 1) a = fun r => shiftedInitialMoments
      ((obsFam b r).comp (testG b j a)) (((b : K) + 1) ^ 2) := by
    funext r k
    simp only [momVec, initialMoments, shiftedInitialMoments, LinearMap.comp_apply]
    rw [testG_stepB b j a hj]
  rw [hshift]
  exact endpoint_initial_independence_iff (fun r => (obsFam b r).comp (testG b j a))
    (relG b j a) (relG_natDegree _ _ _ (by omega)) _
    (relG_endpoint_b b j a hj (fun k => (h.2.1 k).2)) (fun r => pearson_gen b j a h' r)

theorem denG_natDegree (a : Fin 34 → ℕ) : (denG (K := K) a).natDegree = 2 * ∑ i, a i := by
  rw [denG, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Dhpoly_monic (K := K) (a i))]
  simp only [Dhpoly_natDegree]
  rw [Finset.mul_sum]

theorem denG_dvd (b : ℕ) (a : Fin 34 → ℕ) (hab : ∀ i, a i ≤ b) :
    denG (K := K) a ∣ hprod (Finset.Ico (-(b : ℤ)) b) ^ 34 := by
  have h : (hprod (K := K) (Finset.Ico (-(b : ℤ)) b)) ^ 34 =
      ∏ _i : Fin 34, hprod (Finset.Ico (-(b : ℤ)) b) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, denG]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [Dhpoly_eq]
  apply hprod_dvd_of_subset
  intro c hc
  have := hab i
  simp only [Finset.mem_Ico] at hc ⊢
  omega

theorem denG_eval_int_ne_zero (a : Fin 34 → ℕ) (m : ℤ) : (denG (K := K) a).eval (m : K) ≠ 0 := by
  rw [denG, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [Dhpoly_eq]
  exact hprod_eval_int_ne_zero _ m

theorem numG_window (b : ℕ) : numG (K := K) b 5 = numG (b + 1) 0 := by
  simp [numG]

theorem window_gen (b : ℕ) (a : Fin 34 → ℕ) (h : Admissible b 5 a) :
    momVec (K := K) b 5 a = momVec (b + 1) 0 a := by
  obtain ⟨_, hb, hs⟩ := h
  have htest : testG (K := K) b 5 a = testG (b + 1) 0 a := by
    refine LinearMap.ext fun P => ?_
    change algebraMap K[X] (RatFunc K) (numG b 5 * P.comp (X ^ 2)) / _ =
      algebraMap K[X] (RatFunc K) (numG (b + 1) 0 * P.comp (X ^ 2)) / _
    rw [numG_window]
  funext r k
  change obsFam b r (testG b 5 a (X ^ k.val)) = obsFam (b + 1) r (testG (b + 1) 0 a (X ^ k.val))
  rw [htest]
  have hdeg : (numG (K := K) (b + 1) 0 * (X ^ k.val).comp (X ^ 2)).natDegree < (denG (K := K) a).natDegree := by
    have h1 := numG_natDegree_le (K := K) (b + 1) 0
    have h2 : ((X ^ k.val).comp (X ^ 2) : K[X]).natDegree = 2 * k.val := by
      rw [X_pow_comp, ← pow_mul, natDegree_X_pow, mul_comm]
    have h3 := denG_natDegree (K := K) a
    have hk := k.isLt
    refine (Polynomial.natDegree_mul_le).trans_lt ?_
    rw [h2, h3]
    omega
  obtain ⟨e, he⟩ := half_partialFractions_dvd (Finset.Ico (-(b : ℤ)) b) 34
    (numG (K := K) (b + 1) 0 * (X ^ k.val).comp (X ^ 2)) (denG a) (denG_ne_zero a)
    (denG_dvd b a (fun i => (hb i).2)) hdeg
  have hF : testG (K := K) (b + 1) 0 a (X ^ k.val) = pfSum (Finset.Ico (-(b : ℤ)) b) e := he
  have hbd : coeffAt ((b : K) + 1) 4 (testG (K := K) (b + 1) 0 a (X ^ k.val)) = 0 := by
    obtain ⟨R, hR⟩ := Dpoly_succ_factor (K := K) b
    have hfac : numG (K := K) (b + 1) 0 * (X ^ k.val).comp (X ^ 2) =
        (X - C ((b : K) + 1)) ^ 5 * (R ^ 5 * (X ^ k.val).comp (X ^ 2)) := by
      simp only [numG, Nat.sub_zero, pow_zero, mul_one]
      rw [hR]
      ring
    change coeffAt _ 4 (algebraMap K[X] (RatFunc K) (numG (b + 1) 0 * (X ^ k.val).comp (X ^ 2)) /
      algebraMap K[X] (RatFunc K) (denG a)) = 0
    rw [hfac]
    apply coeffAt_boundary_factor _ _ _ _ 5 4 (by norm_num)
    have := denG_eval_int_ne_zero (K := K) a ((b : ℤ) + 1)
    push_cast at this
    exact this
  rw [hF] at hbd ⊢
  refine Fin.cases ?_ (fun i' => ?_) r
  · change rObs b _ = rObs (b + 1) _
    have := rObs_window_sum (K := K) b e
    rw [hbd, mul_zero, sub_eq_zero] at this
    exact this.symm
  · change cObs b (i'.val + 3) _ = cObs (b + 1) (i'.val + 3) _
    exact (cObs_window_sum b _ (by omega) e).symm

theorem family_iff_top (b : ℕ) : ∀ (d : ℕ) (a : Fin 34 → ℕ), (∑ i, (b - a i)) = d → Admissible b 0 a →
    (LinearIndependent K (momVec (K := K) b 0 a) ↔
      LinearIndependent K (momVec (K := K) b 0 (fun _ => b))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd ha
  by_cases hex : ∃ i, a i < b
  · obtain ⟨i, hi⟩ := hex
    have hadm' := admissible_update b 0 a i ha hi
    have hlt : ∑ k, (b - Function.update a i (a i + 1) k) < d := by
      rw [← hd]
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hk : k = i
        · rw [hk, Function.update_self]; omega
        · rw [Function.update_of_ne hk]
      · exact ⟨i, Finset.mem_univ _, by rw [Function.update_self]; omega⟩
    rw [← stepA_gen b a i ha hi]
    exact ih _ hlt _ rfl hadm'
  · push Not at hex
    have : a = fun _ => b := funext fun i => le_antisymm (ha.2.1 i).2 (hex i)
    rw [this]

theorem family_top (hseed : LinearIndependent K (momVec (K := K) 1 0 (fun _ => 1))) :
    ∀ b, 1 ≤ b → LinearIndependent K (momVec (K := K) b 0 (fun _ => b)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact hseed
  | succ b hb ih =>
    have hadm : ∀ j, j ≤ 5 → Admissible b j (fun _ : Fin 34 => b) := by
      intro j hj
      refine ⟨hj, fun _ => ⟨hb, le_rfl⟩, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have h1 := (stepB_gen (K := K) b 0 _ (by norm_num) (hadm 1 (by norm_num))).mpr ih
    have h2 := (stepB_gen (K := K) b 1 _ (by norm_num) (hadm 2 (by norm_num))).mpr h1
    have h3 := (stepB_gen (K := K) b 2 _ (by norm_num) (hadm 3 (by norm_num))).mpr h2
    have h4 := (stepB_gen (K := K) b 3 _ (by norm_num) (hadm 4 (by norm_num))).mpr h3
    have h5 := (stepB_gen (K := K) b 4 _ (by norm_num) (hadm 5 (by norm_num))).mpr h4
    have h4 : LinearIndependent K (momVec (K := K) (b + 1) 0 (fun _ => b)) := by
      rw [← window_gen b _ (hadm 5 le_rfl)]
      exact h5
    have hadm' : Admissible (b + 1) 0 (fun _ : Fin 34 => b) := by
      refine ⟨by norm_num, fun _ => ⟨hb, Nat.le_succ b⟩, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    exact (family_iff_top (b + 1) _ _ rfl hadm').mp h4

theorem family_gen (hseed : LinearIndependent K (momVec (K := K) 1 0 (fun _ => 1)))
    (b : ℕ) (a : Fin 34 → ℕ) (hb : 1 ≤ b) (h : Admissible b 0 a) :
    LinearIndependent K (momVec (K := K) b 0 a) :=
  (family_iff_top b _ a rfl h).mpr (family_top hseed b hb)

theorem stepAProp : StepAProp := fun b a i h hi => stepA_gen (K := ℝ) b a i h hi

theorem stepBProp : StepBProp := fun b j a hj h => stepB_gen (K := ℝ) b j a hj h

theorem windowProp : WindowProp := fun b a h => window_gen (K := ℝ) b a h

theorem familyIndep_of_seed (hseed : SeedProp) : FamilyIndepProp :=
  fun b a hb h => family_gen (K := ℝ) hseed b a hb h

end Beta38.Rank.IN
