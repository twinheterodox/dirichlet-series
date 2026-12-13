module

/- Adapted from beta-4-22-irrationality, Beta22/Ident/Test.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Ident.Outline

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Ident

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem halfPt_injective : Function.Injective (halfPt (K := K)) := by
  intro c c' h
  simp only [halfPt, add_left_inj, Int.cast_inj] at h
  exact h

theorem halfPt_neg (c : ℤ) : halfPt (K := K) (-c - 1) = -halfPt c := by
  simp only [halfPt]
  push_cast
  ring

theorem Ico_succ_eq (a : ℕ) :
    Finset.Ico (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ) =
      insert (-(a : ℤ) - 1) (insert (a : ℤ) (Finset.Ico (-(a : ℤ)) a)) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

theorem Dhpoly_eq_ptProd (a : ℕ) :
    Dhpoly (K := K) a = ptProd (Finset.Ico (-(a : ℤ)) a) halfPt := by
  induction a with
  | zero => simp [Dhpoly, ptProd]
  | succ a ih =>
    have h1 : halfPt (K := K) (-(a : ℤ) - 1) = -((a : K) + 1 / 2) := by
      simp only [halfPt]; push_cast; ring
    have h2 : halfPt (K := K) (a : ℤ) = (a : K) + 1 / 2 := by simp [halfPt]
    have hfac : (X ^ 2 - C (((a : K) + 1 / 2) ^ 2) : K[X]) =
        (X - C (halfPt (-(a : ℤ) - 1))) * (X - C (halfPt (a : ℤ))) := by
      rw [h1, h2, map_neg, map_pow]
      ring
    rw [Dhpoly, Finset.prod_range_succ, ← Dhpoly, ih, ptProd, ptProd, Ico_succ_eq,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), hfac]
    ring

theorem Dhpoly_monic (a : ℕ) : (Dhpoly (K := K) a).Monic := by
  rw [Dhpoly_eq_ptProd]; exact ptProd_monic _ _

theorem Dhpoly_natDegree (a : ℕ) : (Dhpoly (K := K) a).natDegree = 2 * a := by
  rw [Dhpoly_eq_ptProd, ptProd_natDegree, Int.card_Ico]
  omega

theorem window_eq_ptProd (n : ℕ) : Dhpoly (K := K) (bN n) = ptProd (window n) halfPt :=
  Dhpoly_eq_ptProd _

theorem aN_le_bN (n : ℕ) (i : Fin 34) : aN n i ≤ bN n := by
  have h : profileA i ≤ 1000 := by fin_cases i <;> decide
  simp only [aN, bN]
  exact Nat.mul_le_mul_right n h

theorem sum_aN (n : ℕ) : ∑ i, aN n i = 17979 * n := by
  simp only [aN, ← Finset.sum_mul]
  congr 1

def padFactor (a b : ℕ) : K[X] :=
  ptProd (Finset.Ico (-(b : ℤ)) b \ Finset.Ico (-(a : ℤ)) a) halfPt

theorem padFactor_mul (a b : ℕ) (hab : a ≤ b) :
    padFactor (K := K) a b * Dhpoly a = Dhpoly b := by
  rw [Dhpoly_eq_ptProd, Dhpoly_eq_ptProd, padFactor, ptProd, ptProd, ptProd,
    Finset.prod_sdiff (Finset.Ico_subset_Ico (by omega) (by omega))]

theorem padFactor_monic (a b : ℕ) : (padFactor (K := K) a b).Monic := ptProd_monic _ _

def padPoly (n : ℕ) : K[X] := ∏ i, padFactor (aN n i) (bN n)

theorem padPoly_mul (n : ℕ) : padPoly (K := K) n * denPoly n = Dhpoly (bN n) ^ 34 := by
  rw [padPoly, denPoly, ← Finset.prod_mul_distrib]
  simp_rw [padFactor_mul _ _ (aN_le_bN n _)]
  simp

theorem padPoly_monic (n : ℕ) : (padPoly (K := K) n).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _i _ => padFactor_monic _ _)

theorem denPoly_monic (n : ℕ) : (denPoly (K := K) n).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _i _ => Dhpoly_monic _)

theorem denPoly_natDegree (n : ℕ) : (denPoly (K := K) n).natDegree = 35958 * n := by
  rw [denPoly, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Dhpoly_monic _)]
  simp_rw [Dhpoly_natDegree]
  rw [← Finset.mul_sum, sum_aN]
  ring

theorem Dpoly_monic (b : ℕ) : (Dpoly (K := K) b).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _j _ => Polynomial.monic_X_add_C _)

theorem Dpoly_natDegree (b : ℕ) : (Dpoly (K := K) b).natDegree = 2 * b + 1 := by
  rw [Dpoly, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
  omega

theorem numPoly_natDegree (n : ℕ) : (numPoly (K := K) n).natDegree = 5 * (2 * bN n + 1) := by
  rw [numPoly, (Dpoly_monic _).natDegree_pow, Dpoly_natDegree]

def padNum (n : ℕ) (P : K[X]) : K[X] :=
  C (normConst n : K) * (numPoly n * P.comp (X ^ 2)) * padPoly n

theorem testRat_fraction (n : ℕ) (P : K[X]) :
    testRat n P = algebraMap K[X] (RatFunc K) (C (normConst n : K) * (numPoly n * P.comp (X ^ 2))) /
      algebraMap K[X] (RatFunc K) (denPoly n) := by
  change RatFunc.C _ * (_ / _) = _
  rw [map_mul (algebraMap K[X] (RatFunc K)) (C _), RatFunc.algebraMap_C, mul_div_assoc]

theorem testRat_padded (n : ℕ) (P : K[X]) :
    testRat n P = algebraMap K[X] (RatFunc K) (padNum n P) /
      algebraMap K[X] (RatFunc K) (Dhpoly (bN n) ^ 34) := by
  have hden : algebraMap K[X] (RatFunc K) (denPoly n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (denPoly_monic n).ne_zero
  have hpad : algebraMap K[X] (RatFunc K) (padPoly n) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (padPoly_monic n).ne_zero
  rw [testRat_fraction, ← padPoly_mul, padNum,
    div_eq_div_iff hden (by rw [map_mul]; exact mul_ne_zero hpad hden)]
  simp only [map_mul]
  ring

theorem padNum_natDegree_lt (n : ℕ) (hn : 1 ≤ n) (P : K[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    (padNum n P).natDegree < (Dhpoly (K := K) (bN n) ^ 34).natDegree := by
  have hpd : (padPoly (K := K) n).natDegree + 35958 * n = 34 * (2 * bN n) := by
    have h := congrArg Polynomial.natDegree (padPoly_mul (K := K) n)
    rw [Polynomial.natDegree_mul (padPoly_monic n).ne_zero (denPoly_monic n).ne_zero,
      denPoly_natDegree, (Dhpoly_monic _).natDegree_pow, Dhpoly_natDegree] at h
    exact h
  rw [(Dhpoly_monic _).natDegree_pow, Dhpoly_natDegree]
  have h1 := Polynomial.natDegree_mul_le (p := C (normConst n : K) * (numPoly n * P.comp (X ^ 2)))
    (q := padPoly n)
  have h2 := Polynomial.natDegree_C_mul_le (normConst n : K) (numPoly n * P.comp (X ^ 2))
  have h3 := Polynomial.natDegree_mul_le (p := numPoly (K := K) n) (q := P.comp (X ^ 2))
  have h4 : (P.comp (X ^ 2 : K[X])).natDegree = P.natDegree * 2 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  rw [numPoly_natDegree, h4] at h3
  unfold padNum
  simp only [bN, Nn] at *
  omega

theorem testRat_partialFractions : PartialFractionsProp K := by
  intro n hn P hP
  have hdeg := padNum_natDegree_lt (K := K) n hn P hP
  rw [window_eq_ptProd] at hdeg
  obtain ⟨d, hd⟩ := partialFractions_Icc (window n) halfPt halfPt_injective 34 (padNum n P) hdeg
  have hf : testRat n P = ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34, d c l • ratPole (halfPt c) l := by
    rw [testRat_padded, window_eq_ptProd, hd]
  conv_lhs => rw [hf]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro l hl
  rw [show kappa n P c l = d c l from coeffAt_recover (window n) (Finset.Icc 1 34)
    (fun l hl => by simp at hl; omega) halfPt halfPt_injective d (testRat n P) hf c hc l hl]

theorem Dpoly_comp_neg (b : ℕ) : (Dpoly (K := K) b).comp (-X) = -Dpoly b := by
  have h1 : ∀ j : ℤ, (X + C (j : K)).comp (-X) = (-1) * (X + C (((-j : ℤ)) : K)) := by
    intro j; simp; ring
  rw [Dpoly, Polynomial.prod_comp]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Int.card_Icc]
  have h2 : ∏ j ∈ Finset.Icc (-(b : ℤ)) b, (X + C (((-j : ℤ)) : K)) =
      ∏ j ∈ Finset.Icc (-(b : ℤ)) b, (X + C (j : K)) := by
    apply Finset.prod_nbij' (fun j => -j) (fun j => -j)
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; simp
    · intro j _; simp
    · intro j _; simp
  rw [h2, show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega, pow_succ, pow_mul]
  simp

theorem Dhpoly_comp_neg (a : ℕ) : (Dhpoly (K := K) a).comp (-X) = Dhpoly a := by
  simp [Dhpoly, Polynomial.prod_comp]

theorem denPoly_comp_neg (n : ℕ) : (denPoly (K := K) n).comp (-X) = denPoly n := by
  simp [denPoly, Polynomial.prod_comp, Dhpoly_comp_neg]

theorem testRat_reflect (n : ℕ) (P : K[X]) : ratReflect (testRat n P) = -testRat n P := by
  rw [testRat_fraction, ratReflect_fraction, denPoly_comp_neg, ← neg_div, ← map_neg]
  congr 2
  simp only [Polynomial.mul_comp, Polynomial.C_comp, numPoly, Polynomial.pow_comp, Dpoly_comp_neg,
    Polynomial.comp_assoc, Polynomial.X_comp, neg_sq]
  ring

theorem kappa_reflect : KappaReflectProp K := by
  intro n hn P hP c hc l hl
  have hf := testRat_partialFractions n hn P hP
  set f := testRat n P with hfdef
  have hr : ratReflect f = ∑ c ∈ window n, ∑ l ∈ Finset.Icc 1 34,
      ((-1 : K) ^ l * kappa n P (-c - 1) l) • ratPole (halfPt c) l := by
    conv_lhs => rw [hf]
    simp only [map_sum, AlgHom.map_smul_of_tower, ratReflect_pole, smul_smul]
    apply Finset.sum_nbij' (fun c => -c - 1) (fun c => -c - 1)
    · intro j hj; simp only [window, Finset.mem_Ico] at hj ⊢; omega
    · intro j hj; simp only [window, Finset.mem_Ico] at hj ⊢; omega
    · intro j _; simp
    · intro j _; simp
    · intro j _
      apply Finset.sum_congr rfl
      intro l _
      rw [halfPt_neg, show -(-j - 1) - 1 = j by ring]
      congr 1
      ring
  have h1 := coeffAt_recover (window n) (Finset.Icc 1 34) (fun l hl => by simp at hl; omega) halfPt
    halfPt_injective _ (ratReflect f) hr c hc l hl
  rw [hfdef, testRat_reflect, map_neg] at h1
  have h2 : ((-1 : K) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  calc kappa n P (-c - 1) l = ((-1 : K) ^ l) ^ 2 * kappa n P (-c - 1) l := by rw [h2, one_mul]
    _ = (-1 : K) ^ l * ((-1 : K) ^ l * kappa n P (-c - 1) l) := by ring
    _ = (-1 : K) ^ l * (-kappa n P c l) := by rw [← h1]
    _ = (-1 : K) ^ (l + 1) * kappa n P c l := by ring

end Beta38.Ident
