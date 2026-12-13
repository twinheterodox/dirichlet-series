module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/IndepPearson.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.IndepObs

@[expose] public section

noncomputable section

namespace Beta38.Rank.IN

open Polynomial Beta38 Beta38.Rank

variable {K : Type*} [Field K] [CharZero K]

set_option linter.unusedSectionVars false

@[simp] theorem oddCompress_coeff (f : K[X]) (j : ℕ) :
    (oddCompress f).coeff j = f.coeff (2 * j + 1) := by
  simp [oddCompress, Polynomial.coeff_contract, Polynomial.coeff_divX, mul_comm]

theorem oddCompress_reassembly (f : K[X]) :
    (2 : K) • (X * expand K 2 (oddCompress f)) = f - f.comp (-X) := by
  ext j
  have href : (f.comp (-X)).coeff j = f.coeff j * (-1 : K) ^ j := by
    rw [show (-X : K[X]) = C (-1) * X by simp, Polynomial.comp_C_mul_X_coeff]
  rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_sub, href]
  rcases Nat.even_or_odd j with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hj : j = 2 * a := by omega
    clear ha
    subst j
    cases a with
    | zero => simp
    | succ a =>
        rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Polynomial.coeff_X_mul,
          Polynomial.coeff_expand (by decide)]
        have hn : ¬2 ∣ 2 * a + 1 := by omega
        simp [hn, pow_add, pow_mul]
  · have hj : j = 2 * a + 1 := by omega
    clear ha
    subst j
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide), oddCompress_coeff]
    simp [pow_add, pow_mul, smul_eq_mul]
    ring

theorem pearsonOp_reassembly (A q : K[X]) :
    X * expand K 2 (pearsonOp A q) = A * q.comp ((X + 1) ^ 2) - A.comp (-X) * q.comp ((X - 1) ^ 2) := by
  change X * expand K 2 ((2 : K) • oddCompress (A * q.comp ((X + 1) ^ 2))) = _
  rw [map_smul, mul_smul_comm, oddCompress_reassembly, Polynomial.mul_comp, Polynomial.comp_assoc]
  congr 2
  simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  ring

theorem pearsonOp_eval_identity (A q : K[X]) (a : K) :
    a * (pearsonOp A q).eval (a ^ 2) =
      A.eval a * q.eval ((a + 1) ^ 2) - A.eval (-a) * q.eval ((a - 1) ^ 2) := by
  have h := congrArg (Polynomial.eval a) (pearsonOp_reassembly A q)
  simpa [Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp, mul_left_comm, mul_assoc] using h

theorem pearsonOp_scaled_reassembly (A q : K[X]) :
    (C 2 * X) * (pearsonOp A q).comp (C 4 * X ^ 2) =
      A.comp (C 2 * X) * q.comp ((C 2 * X + 1) ^ 2) - A.comp (-C 2 * X) * q.comp ((C 2 * X - 1) ^ 2) := by
  have h := congrArg (fun p : K[X] => p.comp (C 2 * X)) (pearsonOp_reassembly A q)
  simp only [Polynomial.mul_comp, Polynomial.expand_eq_comp_X_pow, Polynomial.comp_assoc,
    Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.neg_comp,
    Polynomial.one_comp, Polynomial.X_comp] at h
  have hs : (C 2 * X) ^ 2 = (C 4 * X ^ 2 : K[X]) := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [hs, ← neg_mul] at h
  exact h

theorem taylor_prod_fin (r : K) {n : ℕ} (f : Fin n → K[X]) :
    (∏ i, f i).taylor r = ∏ i, (f i).taylor r := by
  have h := map_prod (Polynomial.taylorAlgHom r) f Finset.univ
  exact h

def Aplus (a : Fin 34 → ℕ) : K[X] := ∏ i, (X + C ((a i : K) - 1 / 2))

def Aminus (a : Fin 34 → ℕ) : K[X] := ∏ i, (X - C ((a i : K) - 1 / 2))

def Qt (a : Fin 34 → ℕ) : K[X] := ∏ i, DhTrim (a i)

def Pp (b j : ℕ) : K[X] := (X + C ((b : K) + 1)) ^ (5 - j) * (X + C ((b : K) + 2)) ^ j

def Pmi (b j : ℕ) : K[X] := (C ((b : K) + 1) - X) ^ (5 - j) * (C ((b : K) + 2) - X) ^ j

def Pm' (b j : ℕ) : K[X] := (X - C (b : K)) ^ (5 - j) * (X - C ((b : K) + 1)) ^ j

def TN (b j : ℕ) : K[X] := C 2 ^ 40 * (X - C (1 / 2 : K)) * Pmi b j * numG b j

def Tfun (b j : ℕ) (a : Fin 34 → ℕ) : RatFunc K := rf (TN b j) / rf (Qt a)

theorem denG_eq_Aplus (a : Fin 34 → ℕ) (ha : ∀ i, 1 ≤ a i) :
    denG (K := K) a = Aplus a * Qt a := by
  rw [denG, Aplus, Qt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => Dhpoly_trim (a i) (ha i))

theorem Qt_shift (a : Fin 34 → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (Qt (K := K) a).taylor 1 * Aminus a = denG a := by
  rw [Qt, taylor_prod_fin, Aminus, denG, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => DhTrim_shift (a i) (ha i))

theorem numG_shift (b j : ℕ) : (numG (K := K) b j).taylor 1 * Pm' b j = numG b j * Pp b j := by
  have h1 := Dpoly_shift (K := K) b
  have h2 := Dpoly_shift (K := K) (b + 1)
  push_cast at h2
  rw [numG, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_pow, Pm', Pp]
  rw [show ((b : K) + 1 + 1) = (b : K) + 2 by ring] at h2
  calc ((Dpoly b).taylor 1) ^ (5 - j) * ((Dpoly (b + 1)).taylor 1) ^ j *
        ((X - C (b : K)) ^ (5 - j) * (X - C ((b : K) + 1)) ^ j)
      = ((Dpoly b).taylor 1 * (X - C (b : K))) ^ (5 - j) *
          ((Dpoly (b + 1)).taylor 1 * (X - C ((b : K) + 1))) ^ j := by rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [h1, h2, mul_pow, mul_pow]; ring

theorem Pn_eq (b j : ℕ) (hj : j ≤ 5) :
    (C (b : K) - X) ^ (5 - j) * (C ((b : K) + 1) - X) ^ j = -Pm' (K := K) b j := by
  have e1 : (C (b : K) - X) = (-1) * (X - C (b : K)) := by ring
  have e2 : (C ((b : K) + 1) - X) = (-1) * (X - C ((b : K) + 1)) := by ring
  rw [Pm', e1, e2, mul_pow, mul_pow]
  have : (-1 : K[X]) ^ (5 - j) * (-1) ^ j = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hj]; norm_num
  linear_combination ((X - C (b : K)) ^ (5 - j) * (X - C ((b : K) + 1)) ^ j) * this

theorem TN_shift (b j : ℕ) :
    (TN (K := K) b j).taylor 1 = C 2 ^ 40 * (X + C (1 / 2 : K)) *
      ((C (b : K) - X) ^ (5 - j) * (C ((b : K) + 1) - X) ^ j) * (numG b j).taylor 1 := by
  rw [TN, Pmi]
  simp only [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
    Polynomial.taylor_C]
  have e1 : (X + C (1 : K) - C (1 / 2 : K)) = X + C (1 / 2) := by
    rw [add_sub_assoc, ← map_sub]; norm_num
  have e2 : (C ((b : K) + 1) - (X + C 1)) = C (b : K) - X := by
    rw [map_add]; ring
  have e3 : (C ((b : K) + 2) - (X + C 1)) = C ((b : K) + 1) - X := by
    rw [map_add, map_add, show (2 : K) = 1 + 1 by norm_num, map_add]; ring
  rw [e1, e2, e3]

theorem BG_comp_two (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) :
    (BG (K := K) b j a).comp (C 2 * X) =
      C 2 * C 2 ^ 40 * X * (X + C (1 / 2 : K)) * Pp b j * Aminus a := by
  have f1 : (C 2 * X + 1 : K[X]) = C 2 * (X + C (1 / 2)) := by
    rw [mul_add, ← map_mul]; norm_num
  have f2 : (C 2 * X + C (2 * (b : K) + 2) : K[X]) = C 2 * (X + C ((b : K) + 1)) := by
    rw [mul_add, ← map_mul]; congr 2; ring
  have f3 : (C 2 * X + C (2 * (b : K) + 4) : K[X]) = C 2 * (X + C ((b : K) + 2)) := by
    rw [mul_add, ← map_mul]; congr 2; ring
  have f4 : ∀ i, (C 2 * X - C (2 * (a i : K) - 1) : K[X]) = C 2 * (X - C ((a i : K) - 1 / 2)) := by
    intro i; rw [mul_sub, ← map_mul]; congr 2; ring
  simp only [BG, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, Polynomial.prod_comp]
  rw [f1, f2, f3, Finset.prod_congr rfl (fun i _ => f4 i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow, Pp, Aminus]
  have hp : (C 2 : K[X]) ^ (5 - j) * C 2 ^ j = C 2 ^ 5 := by rw [← pow_add, Nat.sub_add_cancel hj]
  linear_combination (C 2 * X * (C 2 * (X + C (1 / 2 : K))) * (X + C ((b : K) + 1)) ^ (5 - j) *
    (X + C ((b : K) + 2)) ^ j * (C 2 ^ 34 * ∏ i, (X - C ((a i : K) - 1 / 2)))) * hp

theorem BG_comp_negtwo (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) :
    (BG (K := K) b j a).comp (-C 2 * X) =
      C 2 * C 2 ^ 40 * X * (X - C (1 / 2 : K)) * Pmi b j * Aplus a := by
  have f1 : (-C 2 * X + 1 : K[X]) = -(C 2 * (X - C (1 / 2))) := by
    rw [mul_sub, ← map_mul]; norm_num; ring
  have f2 : (-C 2 * X + C (2 * (b : K) + 2) : K[X]) = C 2 * (C ((b : K) + 1) - X) := by
    rw [mul_sub, ← map_mul]; ring_nf
  have f3 : (-C 2 * X + C (2 * (b : K) + 4) : K[X]) = C 2 * (C ((b : K) + 2) - X) := by
    rw [mul_sub, ← map_mul]; ring_nf
  have f4 : ∀ i, (-C 2 * X - C (2 * (a i : K) - 1) : K[X]) = -C 2 * (X + C ((a i : K) - 1 / 2)) := by
    intro i; rw [mul_add, neg_mul, neg_mul, ← map_mul]; ring_nf
  simp only [BG, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, Polynomial.prod_comp]
  rw [f1, f2, f3, Finset.prod_congr rfl (fun i _ => f4 i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow, Pmi, Aplus]
  have hp : (C 2 : K[X]) ^ (5 - j) * C 2 ^ j = C 2 ^ 5 := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hn : (-C 2 : K[X]) ^ 34 = C 2 ^ 34 := by rw [neg_pow]; norm_num
  rw [hn]
  linear_combination (-C 2 * X * -(C 2 * (X - C (1 / 2 : K))) * (C ((b : K) + 1) - X) ^ (5 - j) *
    (C ((b : K) + 2) - X) ^ j * (C 2 ^ 34 * ∏ i, (X + C ((a i : K) - 1 / 2)))) * hp

theorem relG_comp_sq (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) :
    C 2 * X * (relG (K := K) b j a).comp (X ^ 2) =
      C 2 * C 2 ^ 40 * X * ((X + C (1 / 2 : K)) * Pp b j * Aminus a - (X - C (1 / 2 : K)) * Pmi b j * Aplus a) := by
  have h := pearsonOp_scaled_reassembly (BG (K := K) b j a) 1
  simp only [Polynomial.one_comp, mul_one] at h
  have e : (relG (K := K) b j a).comp (X ^ 2) = (pearsonOp (BG b j a) 1).comp (C 4 * X ^ 2) := by
    rw [relG, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [e, h, BG_comp_two b j a hj, BG_comp_negtwo b j a hj]
  ring

theorem weight_identity_poly (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) (ha : ∀ i, 1 ≤ a i) :
    numG (K := K) b j * (relG b j a).comp (X ^ 2) * (Qt a * (Qt a).taylor 1) =
      -(TN b j * (Qt a).taylor 1 + (TN b j).taylor 1 * Qt a) * denG a := by
  have hX : (C 2 * X : K[X]) ≠ 0 := mul_ne_zero (by simp) Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX
  have hF3 := relG_comp_sq (K := K) b j a hj
  have hF1 := denG_eq_Aplus (K := K) a ha
  have hF2 := Qt_shift (K := K) a ha
  have hF4 := numG_shift (K := K) b j
  rw [TN_shift, Pn_eq b j hj, TN]
  linear_combination numG b j * Qt a * (Qt a).taylor 1 * hF3
    + C 2 * X * C 2 ^ 40 * (X - C (1 / 2 : K)) * Pmi b j * numG b j * (Qt a).taylor 1 * hF1
    + C 2 * X * C 2 ^ 40 * (X + C (1 / 2 : K)) * Pm' b j * (numG b j).taylor 1 * Qt a * hF2
    - C 2 * X * C 2 ^ 40 * (X + C (1 / 2 : K)) * Qt a * (Qt a).taylor 1 * Aminus a * hF4

theorem Qt_ne_zero (a : Fin 34 → ℕ) : Qt (K := K) a ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ (fun i _ => DhTrim_monic (K := K) (a i))).ne_zero

theorem denG_ne_zero (a : Fin 34 → ℕ) : denG (K := K) a ≠ 0 :=
  (Polynomial.monic_prod_of_monic _ _ (fun i _ => Dhpoly_monic (K := K) (a i))).ne_zero

theorem weight_identity (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) (ha : ∀ i, 1 ≤ a i) :
    testG (K := K) b j a (relG b j a) = -(Tfun b j a + ratShift 1 (Tfun b j a)) := by
  have hQ : rf (Qt (K := K) a) ≠ 0 := RatFunc.algebraMap_ne_zero (Qt_ne_zero a)
  have hQ1 : rf ((Qt (K := K) a).taylor 1) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (by
      intro h
      exact Qt_ne_zero (K := K) a ((Polynomial.taylor_injective 1) (by rw [h, map_zero])))
  have hD : rf (denG (K := K) a) ≠ 0 := RatFunc.algebraMap_ne_zero (denG_ne_zero a)
  change rf (numG b j * (relG b j a).comp (X ^ 2)) / rf (denG a) =
    -(rf (TN b j) / rf (Qt a) + ratShift (1 : K) (rf (TN b j) / rf (Qt a)))
  rw [ratShift_fraction]
  rw [div_add_div _ _ hQ hQ1, ← neg_div, div_eq_div_iff hD (mul_ne_zero hQ hQ1)]
  have h := congrArg (algebraMap K[X] (RatFunc K)) (weight_identity_poly (K := K) b j a hj ha)
  simp only [map_mul, map_neg, map_add] at h
  simp only [rf, map_mul]
  linear_combination h

theorem Qt_dvd (b : ℕ) (a : Fin 34 → ℕ) (hab : ∀ i, a i ≤ b) :
    Qt (K := K) a ∣ hprod (Finset.Ico (1 - (b : ℤ)) b) ^ 34 := by
  have h : (hprod (K := K) (Finset.Ico (1 - (b : ℤ)) b)) ^ 34 =
      ∏ _i : Fin 34, hprod (Finset.Ico (1 - (b : ℤ)) b) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, Qt]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply hprod_dvd_of_subset
  intro c hc
  have := hab i
  simp only [Finset.mem_Ico] at hc ⊢
  omega

theorem Qt_natDegree (a : Fin 34 → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (Qt (K := K) a).natDegree + 34 = 2 * ∑ i, a i := by
  rw [Qt, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => DhTrim_monic (K := K) (a i))]
  simp only [DhTrim_natDegree]
  rw [Finset.mul_sum]
  have : ∑ i : Fin 34, (2 * a i - 1) + ∑ _i : Fin 34, 1 = ∑ i : Fin 34, 2 * a i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by have := ha i; omega)
  simpa using this

theorem numG_natDegree_le (b j : ℕ) :
    (numG (K := K) b j).natDegree ≤ (5 - j) * (2 * b + 1) + j * (2 * b + 3) := by
  rw [numG]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := Polynomial.natDegree_pow_le (p := Dpoly (K := K) b) (n := 5 - j)
  have h2 := Polynomial.natDegree_pow_le (p := Dpoly (K := K) (b + 1)) (n := j)
  rw [Dpoly_natDegree] at h1 h2
  rw [show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at h2
  omega

theorem TN_natDegree_le (b j : ℕ) (hj : j ≤ 5) :
    (TN (K := K) b j).natDegree ≤ 1 + 5 + (5 - j) * (2 * b + 1) + j * (2 * b + 3) := by
  rw [TN, Pmi]
  have hc : ((C 2 : K[X]) ^ 40).natDegree ≤ 0 := by rw [← map_pow, natDegree_C]
  have hx : (X - C (1 / 2 : K)).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
  have hy : ∀ (y : K) (n : ℕ), ((C y - X) ^ n).natDegree ≤ n := by
    intro y n
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (C y - X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    nlinarith
  have h3 := hy ((b : K) + 1) (5 - j)
  have h4 := hy ((b : K) + 2) j
  have h5 := numG_natDegree_le (K := K) b j
  refine (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le hc hx) (Polynomial.natDegree_mul_le_of_le h3 h4)) h5).trans ?_
  omega

theorem Tfun_partialFractions (b j : ℕ) (a : Fin 34 → ℕ) (h : Admissible b j a) :
    ∃ e : ℤ → Fin 34 → K, Tfun b j a = pfSum (Finset.Ico (1 - (b : ℤ)) b) e := by
  obtain ⟨hj, ha, hs⟩ := h
  have hdeg : (TN (K := K) b j).natDegree < (Qt (K := K) a).natDegree := by
    have h1 := TN_natDegree_le (K := K) b j hj
    have h2 := Qt_natDegree (K := K) a (fun i => (ha i).1)
    interval_cases j <;> omega
  exact half_partialFractions_dvd _ 34 _ _ (Qt_ne_zero a) (Qt_dvd b a (fun i => (ha i).2)) hdeg

theorem Qt_eval_int_ne_zero (a : Fin 34 → ℕ) (m : ℤ) : (Qt (K := K) a).eval (m : K) ≠ 0 := by
  rw [Qt, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i _
  exact hprod_eval_int_ne_zero _ m

theorem Tfun_boundary (b j : ℕ) (a : Fin 34 → ℕ) (hj : j ≤ 5) :
    coeffAt ((b : K) + 1) 4 (Tfun (K := K) b j a) = 0 := by
  obtain ⟨R, hR⟩ := Dpoly_succ_factor (K := K) b
  have hfac : TN (K := K) b j = (X - C ((b : K) + 1)) ^ 5 *
      (C 2 ^ 40 * (X - C (1 / 2 : K)) * (-1) ^ (5 - j) * (C ((b : K) + 2) - X) ^ j *
        Dpoly b ^ (5 - j) * R ^ j) := by
    rw [TN, Pmi, numG, hR, show (C ((b : K) + 1) - X) = (-1) * (X - C ((b : K) + 1)) by ring]
    simp only [mul_pow]
    have : (X - C ((b : K) + 1)) ^ 5 = (X - C ((b : K) + 1)) ^ (5 - j) * (X - C ((b : K) + 1)) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [this]
    ring
  rw [Tfun, hfac]
  apply coeffAt_boundary_factor _ _ _ _ 5 4 (by norm_num)
  have := Qt_eval_int_ne_zero (K := K) a ((b : ℤ) + 1)
  push_cast at this
  exact this

theorem pearson_gen (b j : ℕ) (a : Fin 34 → ℕ) (h : Admissible b j a) (i : Fin 18) :
    (obsFam (K := K) b i) (testG b j a (relG b j a)) = 0 := by
  obtain ⟨e, he⟩ := Tfun_partialFractions (K := K) b j a h
  have hbd := Tfun_boundary (K := K) b j a h.1
  rw [weight_identity b j a h.1 (fun i => (h.2.1 i).1), map_neg, neg_eq_zero, he]
  rw [he] at hbd
  refine Fin.cases ?_ (fun i' => ?_) i
  · change rObs b _ = 0
    rw [rObs_telescope, hbd, mul_zero]
  · change cObs b (i'.val + 3) _ = 0
    exact cObs_telescope b _ (by omega) e

theorem pearsonGenProp : PearsonGenProp := fun b j a h i => pearson_gen (K := ℝ) b j a h i

end Beta38.Rank.IN
