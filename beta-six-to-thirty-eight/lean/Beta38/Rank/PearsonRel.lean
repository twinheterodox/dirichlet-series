module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/PearsonRel.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonIdentity
public import Beta38.Rank.PearsonOutline

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial Beta38

variable {K : Type*} [Field K] [CharZero K]

def Tnum (n : ℕ) (q : K[X]) : K[X] :=
  -(C (normConst n : K) * numPoly n * (Bt n).comp (-(C 2 * X)) * q.comp ((C 2 * X - 1) ^ 2))

def Tfun (n : ℕ) (q : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (Tnum n q) / algebraMap K[X] (RatFunc K) (denPoly n)

omit [CharZero K] in
theorem Dhpoly_monic (a : ℕ) : (Dhpoly a : K[X]).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_pow_sub_C _ two_ne_zero)

omit [CharZero K] in
theorem denPoly_monic (n : ℕ) : (denPoly n : K[X]).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Dhpoly_monic _)

omit [CharZero K] in
theorem taylor_comp (r : K) (p s : K[X]) : taylor r (p.comp s) = p.comp (taylor r s) := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.comp_assoc]

theorem testRat_apply (n : ℕ) (P : K[X]) :
    testRat n P = algebraMap K[X] (RatFunc K) (C (normConst n : K) * (numPoly n * P.comp (X ^ 2))) /
      algebraMap K[X] (RatFunc K) (denPoly n) := by
  change RatFunc.C _ * _ = _
  rw [← RatFunc.algebraMap_C, mul_div_assoc', ← map_mul]

theorem testRat_pearson (n : ℕ) (q : K[X]) :
    testRat n ((pearsonOp (Bpoly n) q).comp (C 4 * X)) = -(Tfun n q + ratShift 1 (Tfun n q)) := by
  have hden : algebraMap K[X] (RatFunc K) (denPoly n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (denPoly_monic n).ne_zero
  have hden1 : algebraMap K[X] (RatFunc K) (taylor 1 (denPoly n)) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    rw [Ne, Polynomial.taylor_eq_zero]
    exact (denPoly_monic n).ne_zero
  rw [testRat_apply, pearsonOp_physical, Tfun, ratShift_fraction]
  have htT : taylor 1 (Tnum n q : K[X]) = -(C (normConst n : K) * taylor 1 (numPoly n) *
      (Bt n).comp (-(C 2 * (X + C 1))) * q.comp ((C 2 * X + 1) ^ 2)) := by
    rw [Tnum, map_neg, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul,
      taylor_comp, taylor_comp, Polynomial.taylor_C]
    congr 4
    · simp [Polynomial.taylor_mul, Polynomial.taylor_X, Polynomial.taylor_C]
    · simp only [Polynomial.taylor_pow, map_sub, Polynomial.taylor_mul, Polynomial.taylor_C,
        Polynomial.taylor_X, Polynomial.taylor_one, map_one]
      rw [show (C (2 : K)) = (2 : K[X]) from C_ofNat 2]
      ring
  rw [htT]
  have hw := congrArg (fun p : K[X] => C (normConst n : K) * q.comp ((C 2 * X + 1) ^ 2) * p)
    (weight_pearson (K := K) n)
  have key : algebraMap K[X] (RatFunc K) (C (normConst n : K) * numPoly n * (Bt n).comp (C 2 * X) *
        q.comp ((C 2 * X + 1) ^ 2)) / algebraMap K[X] (RatFunc K) (denPoly n) =
      algebraMap K[X] (RatFunc K) (C (normConst n : K) * taylor 1 (numPoly n) *
        (Bt n).comp (-(C 2 * (X + C 1))) * q.comp ((C 2 * X + 1) ^ 2)) /
        algebraMap K[X] (RatFunc K) (taylor 1 (denPoly n)) := by
    rw [div_eq_div_iff hden hden1, ← map_mul, ← map_mul]
    congr 1
    linear_combination -hw
  have hsplit : algebraMap K[X] (RatFunc K) (C (normConst n : K) * (numPoly n *
        ((Bt n).comp (C 2 * X) * q.comp ((C 2 * X + 1) ^ 2) +
          (Bt n).comp (-(C 2 * X)) * q.comp ((C 2 * X - 1) ^ 2)))) /
        algebraMap K[X] (RatFunc K) (denPoly n) =
      algebraMap K[X] (RatFunc K) (C (normConst n : K) * numPoly n * (Bt n).comp (C 2 * X) *
        q.comp ((C 2 * X + 1) ^ 2)) / algebraMap K[X] (RatFunc K) (denPoly n) +
      algebraMap K[X] (RatFunc K) (C (normConst n : K) * numPoly n * (Bt n).comp (-(C 2 * X)) *
        q.comp ((C 2 * X - 1) ^ 2)) / algebraMap K[X] (RatFunc K) (denPoly n) := by
    rw [← add_div, ← map_add]
    congr 2
    ring
  rw [hsplit, key, Tnum]
  simp only [map_neg, neg_div]
  ring

theorem halfPt_injective : Function.Injective (halfPt : ℤ → K) := by
  intro c c' h
  simp only [halfPt, add_left_inj, Int.cast_inj] at h
  exact h

theorem halfPt_sub_one (c : ℤ) : (halfPt c : K) - 1 = halfPt (c - 1) := by
  simp only [halfPt]
  push_cast
  ring

theorem halfPt_ne_boundary (b : ℕ) (c : ℤ) : (b : K) + 1 ≠ halfPt c := by
  intro h
  have h2 : ((2 * (b : ℤ) + 1 - 2 * c : ℤ) : K) = 0 := by
    simp only [halfPt] at h
    push_cast
    linear_combination 2 * h
  have h3 := Int.cast_eq_zero.mp h2
  omega

theorem Dhpoly_eq_rootProd (a : ℕ) :
    (Dhpoly a : K[X]) = rootProd (Finset.Ico (-(a : ℤ)) a) halfPt := by
  induction a with
  | zero => simp [Dhpoly, rootProd]
  | succ a ih =>
    have hIco : Finset.Ico (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ) =
        insert (-((a + 1 : ℕ) : ℤ)) (insert (a : ℤ) (Finset.Ico (-(a : ℤ)) a)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    rw [Dhpoly, Finset.prod_range_succ, ← Dhpoly, ih, rootProd, rootProd, hIco,
      Finset.prod_insert, Finset.prod_insert]
    · simp only [halfPt]
      push_cast
      rw [show (X ^ 2 - C (((a : K) + 1 / 2) ^ 2) : K[X]) =
          (X - C ((a : K) + 1 / 2)) * (X + C ((a : K) + 1 / 2)) by
        rw [map_pow]; ring]
      rw [show (X - C (-((a : K) + 1) + 1 / 2) : K[X]) = X + C ((a : K) + 1 / 2) by
        rw [show -((a : K) + 1) + 1 / 2 = -((a : K) + 1 / 2) by ring, map_neg]; ring]
      ring
    · simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_insert, Finset.mem_Ico]; push_cast; omega

def poleSet (n : ℕ) : Finset ℤ := Finset.Ico (-(bN n : ℤ) + 1) (bN n)

def Qpoly (n : ℕ) : K[X] := rootProd (poleSet n) halfPt ^ 34

theorem aN_le (n : ℕ) (i : Fin 34) : aN n i ≤ 557 * n := by
  simp only [aN]
  apply Nat.mul_le_mul_right
  fin_cases i <;> simp [profileA]

theorem sum_aN (n : ℕ) : ∑ i, aN n i = 17979 * n := by
  simp only [aN, ← Finset.sum_mul]
  congr 1

theorem denPoly_dvd_Qpoly (n : ℕ) : (denPoly n : K[X]) ∣ Qpoly n := by
  rw [denPoly, Qpoly, show rootProd (poleSet n) (halfPt : ℤ → K) ^ 34 =
    ∏ _i : Fin 34, rootProd (poleSet n) (halfPt : ℤ → K) by simp]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [Dhpoly_eq_rootProd, rootProd, rootProd]
  apply Finset.prod_dvd_prod_of_subset
  intro c hc
  have := aN_le n i
  simp only [Finset.mem_Ico, poleSet, bN] at hc ⊢
  omega

omit [CharZero K] in
theorem Qpoly_ne_zero (n : ℕ) : (Qpoly n : K[X]) ≠ 0 :=
  pow_ne_zero _ (rootProd_monic _ _).ne_zero

theorem natDegree_Dhpoly (a : ℕ) : (Dhpoly a : K[X]).natDegree = 2 * a := by
  rw [Dhpoly_eq_rootProd, rootProd_natDegree, Int.card_Ico]
  omega

theorem natDegree_denPoly (n : ℕ) : (denPoly n : K[X]).natDegree = 35958 * n := by
  rw [denPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Dhpoly_monic _)]
  simp_rw [natDegree_Dhpoly]
  rw [← Finset.mul_sum, sum_aN]
  ring

omit [CharZero K] in
theorem natDegree_Dpoly_le (b : ℕ) : (Dpoly b : K[X]).natDegree ≤ 2 * b + 1 := by
  rw [Dpoly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h : ∀ j ∈ Finset.Icc (-(b : ℤ)) b, (X + C (j : K)).natDegree = 1 :=
    fun j _ => Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl h]
  simp
  omega

omit [CharZero K] in
theorem natDegree_Bt_le (n : ℕ) : (Bt n : K[X]).natDegree ≤ 40 := by
  rw [Bt]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : ((X + 1) * (X + C (2 * (bN n : K) + 2)) ^ 5 : K[X]).natDegree ≤ 6 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C]
    have : (X + 1 : K[X]).natDegree = 1 := by
      rw [show (X + 1 : K[X]) = X + C 1 by simp]; exact Polynomial.natDegree_X_add_C _
    omega
  have h2 : (∏ i, (X - C (2 * (aN n i : K) - 1)) : K[X]).natDegree ≤ 34 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h : ∀ i ∈ (Finset.univ : Finset (Fin 34)),
        (X - C (2 * (aN n i : K) - 1) : K[X]).natDegree = 1 :=
      fun i _ => Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h]
    simp
  omega

omit [CharZero K] in
theorem natDegree_comp_two_le (p : K[X]) (s : K[X]) (hs : s.natDegree ≤ 2) :
    (p.comp s).natDegree ≤ 2 * p.natDegree := by
  refine Polynomial.natDegree_comp_le.trans ?_
  exact (Nat.mul_le_mul_left _ hs).trans (le_of_eq (mul_comm _ _))

theorem natDegree_Tnum_le (n : ℕ) (q : K[X]) :
    (Tnum n q : K[X]).natDegree ≤ 10 * bN n + 45 + 2 * q.natDegree := by
  rw [Tnum, Polynomial.natDegree_neg]
  have hlin : (C 2 * X : K[X]).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_; simp
  have hq : (q.comp ((C 2 * X - 1) ^ 2)).natDegree ≤ 2 * q.natDegree := by
    apply natDegree_comp_two_le
    refine Polynomial.natDegree_pow_le.trans ?_
    have : (C 2 * X - 1 : K[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    omega
  have hB : ((Bt n).comp (-(C 2 * X)) : K[X]).natDegree ≤ 40 := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 := natDegree_Bt_le (K := K) n
    have h2 : (-(C 2 * X) : K[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_neg]; exact hlin
    calc (Bt n : K[X]).natDegree * (-(C 2 * X) : K[X]).natDegree ≤ 40 * 1 :=
          Nat.mul_le_mul h1 h2
      _ = 40 := by norm_num
  have hN : (numPoly n : K[X]).natDegree ≤ 5 * (2 * bN n + 1) := by
    rw [numPoly]
    refine Polynomial.natDegree_pow_le.trans ?_
    exact Nat.mul_le_mul_left _ (natDegree_Dpoly_le _)
  refine Polynomial.natDegree_mul_le.trans ?_
  refine (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _).trans ?_
  have hC : (C (normConst n : K)).natDegree = 0 := Polynomial.natDegree_C _
  omega

theorem Tfun_eq (n : ℕ) (q : K[X]) :
    ∃ E : K[X], Qpoly n = denPoly n * E ∧ E ≠ 0 ∧
      Tfun n q = algebraMap K[X] (RatFunc K) (Tnum n q * E) /
        algebraMap K[X] (RatFunc K) (Qpoly n) := by
  obtain ⟨E, hE⟩ := denPoly_dvd_Qpoly (K := K) n
  have hE0 : E ≠ 0 := by
    rintro rfl
    exact Qpoly_ne_zero (K := K) n (by rw [hE, mul_zero])
  refine ⟨E, hE, hE0, ?_⟩
  rw [Tfun, hE, map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hE0)]

omit [CharZero K] in
theorem neg_one_pow_eq_of_mod (m k : ℕ) (h : m % 2 = k % 2) : (-1 : K) ^ m = (-1) ^ k := by
  rw [← Nat.mod_add_div m 2, ← Nat.mod_add_div k 2, pow_add, pow_add, pow_mul, pow_mul, h]
  simp

omit [CharZero K] in
theorem sign_pred (c : ℤ) : (-1 : K) ^ ((c - 1).natAbs + 1) = -(-1) ^ (c.natAbs + 1) := by
  rw [neg_one_pow_eq_of_mod ((c - 1).natAbs + 1) (c.natAbs + 1 + 1) (by omega), pow_succ]
  ring

omit [CharZero K] in
theorem sign_boundary (c : ℤ) (b : ℕ) (hc : c ≤ b) :
    (-1 : K) ^ c.natAbs * (-1) ^ (((b : ℤ) - c).toNat) = (-1) ^ b := by
  rw [← pow_add]
  exact neg_one_pow_eq_of_mod _ _ (by omega)

def cFun (n k : ℕ) : RatFunc K →ₗ[K] K :=
  ∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n),
    ((-1 : K) ^ (c.natAbs + 1) * 2 ^ (2 * k) * ((2 * k - 1).choose 4 : K)) •
      coeffAt (halfPt c) (-((2 * k - 4 : ℕ) : ℤ))

theorem cPart_eq (n k : ℕ) (P : K[X]) : cPart n k P = cFun n k (testRat n P) := by
  simp [cPart, cFun, LinearMap.sum_apply]

theorem coeffSum_pole (S : Finset ℤ) (w : ℤ → K) (j : ℤ) (hj : j < 0) (c' : ℤ)
    (hc' : c' ∈ S) (l : ℕ) :
    (∑ c ∈ S, w c • coeffAt (halfPt c : K) j) (pole (halfPt c') l) =
      w c' * (if j = -(l : ℤ) then 1 else 0) := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single c']
  · rw [LinearMap.smul_apply, coeffAt_pole_self, smul_eq_mul]
  · intro c _ hne
    rw [LinearMap.smul_apply, coeffAt_pole_other_neg _ _ _ (halfPt_injective.ne hne) _ hj,
      smul_zero]
  · intro h; exact absurd hc' h

theorem cFun_pole_pair (n k : ℕ) (hk : 3 ≤ k) (c : ℤ) (hc : c ∈ poleSet n) (l : ℕ) :
    cFun n k (pole (halfPt c : K) l + ratShift 1 (pole (halfPt c) l)) = 0 := by
  rw [pole_shift, halfPt_sub_one, map_add, cFun]
  simp only [poleSet, Finset.mem_Ico] at hc
  rw [coeffSum_pole _ _ _ (by omega) c (by simp only [Finset.mem_Ico]; omega),
    coeffSum_pole _ _ _ (by omega) (c - 1) (by simp only [Finset.mem_Ico]; omega),
    sign_pred]
  ring

theorem cFun_polynomial_pair (n k : ℕ) (hk : 3 ≤ k) (p : K[X]) :
    cFun n k (algebraMap K[X] (RatFunc K) p + ratShift 1 (algebraMap K[X] (RatFunc K) p)) = 0 := by
  rw [ratShift_polynomial, ← map_add, cFun, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [LinearMap.smul_apply, coeffAt_polynomial_neg _ _ _ (by omega), smul_zero]

theorem cPart_pearson_all_aux (n : ℕ) (k : ℕ) (hk : 3 ≤ k) (q : K[X]) :
    physL (cPart n k : K[X] →ₗ[K] K) (pearsonOp (Bpoly n) q) = 0 := by
  change cPart n k ((pearsonOp (Bpoly n) q).comp (C 4 * X)) = 0
  rw [cPart_eq, testRat_pearson, map_neg, neg_eq_zero]
  obtain ⟨E, -, -, hT⟩ := Tfun_eq (K := K) n q
  obtain ⟨q₀, cc, hpf⟩ := partialFractions (poleSet n) (halfPt : ℤ → K) halfPt_injective 34
    (Tnum n q * E)
  rw [hT, Qpoly, hpf]
  let Φ : RatFunc K →ₗ[K] K := (cFun n k).comp (LinearMap.id + (ratShift (1 : K)).toLinearMap)
  have hΦ : ∀ G, cFun n k (G + ratShift 1 G) = Φ G := fun G => rfl
  rw [hΦ, map_add, map_sum]
  have h0 : Φ (algebraMap K[X] (RatFunc K) q₀) = 0 := cFun_polynomial_pair n k hk q₀
  rw [h0, zero_add]
  apply Finset.sum_eq_zero
  intro c hc
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  have : Φ (pole (halfPt c) (j.val + 1)) = 0 := cFun_pole_pair n k hk c hc _
  rw [this, smul_zero]

theorem cPart_pearson_all : CPartPearsonAllProp := by
  intro K _ _ n _ k hk q
  exact cPart_pearson_all_aux n k hk q

def rCoef (n : ℕ) (c : ℤ) (l : ℕ) : K :=
  (-1 : K) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : K) *
    partialBeta ((bN n : ℤ) - c).toNat (l + 4)

def rFun (n : ℕ) : RatFunc K →ₗ[K] K :=
  -∑ c ∈ Finset.Ico (-(bN n : ℤ)) (bN n), ∑ l ∈ Finset.Icc 1 34,
    rCoef (K := K) n c l • coeffAt (halfPt c) (-(l : ℤ))

theorem rPart_eq (n : ℕ) (P : K[X]) : rPart n P = rFun n (testRat n P) := by
  simp [rPart, rFun, rCoef, LinearMap.sum_apply]

theorem rFun_pole (n : ℕ) (c : ℤ) (hc : c ∈ Finset.Ico (-(bN n : ℤ)) (bN n)) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 34) :
    rFun n (pole (halfPt c : K) l) = -rCoef n c l := by
  rw [rFun, LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_eq_single c]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single l]
    · rw [LinearMap.smul_apply, coeffAt_pole_self, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro l' hl' hne
      rw [LinearMap.smul_apply, coeffAt_pole_self, ite_eq_right (by omega), smul_zero]
    · intro h; exact absurd hl h
  · intro c' _ hne
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro l' hl'
    simp only [Finset.mem_Icc] at hl'
    rw [LinearMap.smul_apply, coeffAt_pole_other_neg _ _ _ (halfPt_injective.ne hne) _ (by omega),
      smul_zero]
  · intro h; exact absurd hc h

omit [CharZero K] in
theorem partialBeta_succ (k s : ℕ) :
    (partialBeta (k + 1) s : K) = partialBeta k s + (-1) ^ k / (2 * (k : K) + 1) ^ s := by
  simp [partialBeta, Finset.sum_range_succ]

theorem rFun_pole_pair (n : ℕ) (c : ℤ) (hc : c ∈ poleSet n) (k : ℕ) (hk : k < 34) :
    rFun n (pole (halfPt c : K) (k + 1) + ratShift 1 (pole (halfPt c) (k + 1))) =
      (-1) ^ (bN n + 1) * coeffAt ((bN n : K) + 1) 4 (pole (halfPt c) (k + 1)) := by
  simp only [poleSet, Finset.mem_Ico] at hc
  rw [pole_shift, halfPt_sub_one, map_add,
    rFun_pole n c (by simp only [Finset.mem_Ico]; omega) _ (by simp only [Finset.mem_Icc]; omega),
    rFun_pole n (c - 1) (by simp only [Finset.mem_Ico]; omega) _
      (by simp only [Finset.mem_Icc]; omega)]
  have hc2 := coeffAt_pole_regular (K := K) (halfPt c) ((bN n : K) + 1) (halfPt_ne_boundary _ _) k 4
  simp only [Nat.cast_ofNat] at hc2
  rw [hc2]
  set N := ((bN n : ℤ) - c).toNat with hNdef
  have hN1 : ((bN n : ℤ) - (c - 1)).toNat = N + 1 := by omega
  have hNc : ((N : ℕ) : K) = (bN n : K) - c := by
    have : ((N : ℕ) : ℤ) = (bN n : ℤ) - c := by omega
    exact_mod_cast this
  have hdist : (bN n : K) + 1 - halfPt c = (2 * (N : K) + 1) / 2 := by
    simp only [halfPt]; rw [hNc]; ring
  have hsign := sign_boundary (K := K) c (bN n) (by omega)
  rw [← hNdef] at hsign
  simp only [rCoef]
  rw [hN1, partialBeta_succ, ← hNdef, sign_pred, hdist]
  have h2N : (2 * (N : K) + 1) ≠ 0 := by
    have : ((2 * N + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
    simpa using this
  rw [show k + 1 + 3 = k + 4 by ring, show k + 1 + 4 = k + 5 by ring,
    show k + 4 + 1 = k + 5 by ring, pow_succ (-1 : K) (bN n), ← hsign, pow_succ (-1 : K) c.natAbs,
    div_pow]
  field_simp
  ring

theorem rFun_polynomial_pair (n : ℕ) (p : K[X]) :
    rFun n (algebraMap K[X] (RatFunc K) p + ratShift 1 (algebraMap K[X] (RatFunc K) p)) = 0 := by
  rw [ratShift_polynomial, ← map_add, rFun, LinearMap.neg_apply, LinearMap.sum_apply, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro c _
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_Icc] at hl
  rw [LinearMap.smul_apply, coeffAt_polynomial_neg _ _ _ (by omega), smul_zero]

omit [CharZero K] in
theorem Bt_neg_factor (n : ℕ) :
    ∃ R : K[X], (Bt n : K[X]).comp (-(C 2 * X)) = (X - C ((bN n : K) + 1)) ^ 5 * R := by
  refine ⟨C (-32) * (-(C 2 * X) + 1) * ∏ i, (-(C 2 * X) - C (2 * (aN n i : K) - 1)), ?_⟩
  rw [Bt_comp]
  simp only [map_add, map_mul, map_one, map_neg, C_ofNat]
  ring

theorem Qpoly_eval_boundary (n : ℕ) : (Qpoly n : K[X]).eval ((bN n : K) + 1) ≠ 0 := by
  rw [Qpoly, rootProd, Polynomial.eval_pow, Polynomial.eval_prod]
  apply pow_ne_zero
  rw [Finset.prod_ne_zero_iff]
  intro c _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  exact halfPt_ne_boundary _ _

theorem Tfun_boundary (n : ℕ) (q : K[X]) : coeffAt ((bN n : K) + 1) 4 (Tfun n q) = 0 := by
  obtain ⟨E, -, -, hT⟩ := Tfun_eq (K := K) n q
  obtain ⟨R, hR⟩ := Bt_neg_factor (K := K) n
  have hnum : Tnum n q * E = (X - C ((bN n : K) + 1)) ^ 5 *
      (-(C (normConst n : K) * numPoly n * R * q.comp ((C 2 * X - 1) ^ 2) * E)) := by
    rw [Tnum, hR]
    ring
  rw [hT, hnum]
  exact coeffAt_boundary_factor _ _ _ (Qpoly_eval_boundary n) 5 4 (by norm_num)

theorem rPart_pearson_aux (n : ℕ) (hn : 1 ≤ n) (q : K[X]) (hq : q.natDegree + 20 ≤ 2 * Nn n) :
    physL (rPart n : K[X] →ₗ[K] K) (pearsonOp (Bpoly n) q) = 0 := by
  change rPart n ((pearsonOp (Bpoly n) q).comp (C 4 * X)) = 0
  rw [rPart_eq, testRat_pearson, map_neg, neg_eq_zero]
  obtain ⟨E, hE, hE0, hT⟩ := Tfun_eq (K := K) n q
  have hdeg : (Tnum n q * E).natDegree < (rootProd (poleSet n) (halfPt : ℤ → K) ^ 34).natDegree := by
    rw [← Qpoly, hE, Polynomial.natDegree_mul (denPoly_monic n).ne_zero hE0, natDegree_denPoly]
    by_cases hT0 : Tnum n q = 0
    · rw [hT0, zero_mul, Polynomial.natDegree_zero]; omega
    rw [Polynomial.natDegree_mul hT0 hE0]
    have := natDegree_Tnum_le (K := K) n q
    simp only [Nn, bN] at hq this
    omega
  obtain ⟨cc, hpf⟩ := partialFractions_proper (poleSet n) (halfPt : ℤ → K) halfPt_injective 34
    (Tnum n q * E) hdeg
  let Φ : RatFunc K →ₗ[K] K := (rFun n).comp (LinearMap.id + (ratShift (1 : K)).toLinearMap) -
    ((-1 : K) ^ (bN n + 1)) • coeffAt ((bN n : K) + 1) 4
  have hΦ : Φ (Tfun n q) = 0 := by
    rw [hT, Qpoly, hpf, map_sum]
    apply Finset.sum_eq_zero
    intro c hc
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    have : Φ (pole (halfPt c) (j.val + 1)) = 0 := by
      change rFun n (pole (halfPt c) (j.val + 1) + ratShift 1 (pole (halfPt c) (j.val + 1))) -
        (-1 : K) ^ (bN n + 1) * coeffAt ((bN n : K) + 1) 4 (pole (halfPt c) (j.val + 1)) = 0
      rw [rFun_pole_pair n c hc j.val j.isLt, sub_self]
    rw [this, smul_zero]
  change rFun n (Tfun n q + ratShift 1 (Tfun n q)) -
    (-1 : K) ^ (bN n + 1) * coeffAt ((bN n : K) + 1) 4 (Tfun n q) = 0 at hΦ
  rw [Tfun_boundary, mul_zero, sub_zero] at hΦ
  exact hΦ

theorem rPart_pearson : RPartPearsonProp := by
  intro K _ _ n hn q hq
  exact rPart_pearson_aux n hn q hq

end Beta38.Rank.PE
