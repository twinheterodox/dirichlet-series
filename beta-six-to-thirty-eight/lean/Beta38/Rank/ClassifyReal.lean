module

/- Adapted from beta-4-22-irrationality, Beta22/Rank/ClassifyReal.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Rank.PearsonRel

@[expose] public section

noncomputable section

namespace Beta38.Rank.PE

open Polynomial Beta38

section Lemma3a

variable {K : Type*} [Field K] [CharZero K]

def finG (n : ℕ) : K[X] :=
  ∏ i, ∏ j ∈ Finset.range (aN n i), (X - C (4 * ((j : K) + 1 / 2) ^ 2))

omit [CharZero K] in
theorem finG_monic (n : ℕ) : (finG n : K[X]).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))

omit [CharZero K] in
theorem denPoly_dvd_finG (n : ℕ) : (denPoly n : K[X]) ∣ (finG n).comp (C 4 * X ^ 2) := by
  rw [finG, Polynomial.prod_comp, denPoly]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [Polynomial.prod_comp, Dhpoly]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  refine ⟨C 4, ?_⟩
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_mul]
  ring

theorem cFun_polynomial (n k : ℕ) (hk : 3 ≤ k) (P : K[X]) :
    cFun n k (algebraMap K[X] (RatFunc K) P) = 0 := by
  rw [cFun, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  rw [LinearMap.smul_apply, coeffAt_polynomial_neg _ _ _ (by omega), smul_zero]

theorem physL_cPart_finG (n k : ℕ) (hk : 3 ≤ k) (h : K[X]) :
    physL (cPart n k : K[X] →ₗ[K] K) (finG n * h) = 0 := by
  change cPart n k ((finG n * h).comp (C 4 * X)) = 0
  rw [cPart_eq, testRat_apply]
  obtain ⟨r, hr⟩ := denPoly_dvd_finG (K := K) n
  have hc : (C 4 * X : K[X]).comp (X ^ 2) = C 4 * X ^ 2 := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have he : ((finG n * h).comp (C 4 * X)).comp (X ^ 2) =
      denPoly n * (r * h.comp (C 4 * X ^ 2)) := by
    rw [Polynomial.comp_assoc, hc, Polynomial.mul_comp, hr]
    ring
  have hden : algebraMap K[X] (RatFunc K) (denPoly n) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact (denPoly_monic n).ne_zero
  rw [he, show C (normConst n : K) * (numPoly n * (denPoly n * (r * h.comp (C 4 * X ^ 2)))) =
      (C (normConst n : K) * numPoly n * (r * h.comp (C 4 * X ^ 2))) * denPoly n by ring,
    map_mul, mul_div_cancel_right₀ _ hden]
  exact cFun_polynomial n k hk _

theorem cPart_finitePearson_aux (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 3 ≤ k) :
    IsFinitePearson (Bpoly n) ((physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ)).comp oddCompress) ∧
    liftedInitialMoments ((physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ)).comp oddCompress) =
      initialMoments (physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ)) := by
  refine ⟨⟨⟨expand ℝ 2 (finG n), (expand_ne_zero two_pos).mpr (finG_monic n).ne_zero, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro f
    rw [LinearMap.comp_apply, oddCompress_even_mul]
    exact physL_cPart_finG n k hk _
  · intro f
    rw [LinearMap.comp_apply, LinearMap.comp_apply, oddCompress_comp_neg, map_neg]
  · intro q
    have h := cPart_pearson_all ℝ n hn k hk q
    change physL (cPart n k : ℝ[X] →ₗ[ℝ] ℝ)
      ((2 : ℝ) • oddCompress (Bpoly n * q.comp ((X + 1) ^ 2))) = 0 at h
    rw [map_smul, smul_eq_mul] at h
    rw [LinearMap.comp_apply]
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · funext j
    simp only [liftedInitialMoments, initialMoments, LinearMap.comp_apply, oddCompress_X_mul_expand]

theorem cPart_finitePearson : CPartFinitePearsonProp := fun n hn k hk =>
  ⟨_, cPart_finitePearson_aux n hn k hk⟩

end Lemma3a

section Complexify

def complexify (U : ℝ[X] →ₗ[ℝ] ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun m => ((U (X ^ m) : ℝ) : ℂ) • LinearMap.id)

theorem complexify_monomial (U : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) (a : ℂ) :
    complexify U (monomial m a) = a * (U (X ^ m) : ℂ) := by
  simp [complexify, Polynomial.lsum_apply, Polynomial.sum_monomial_index, mul_comm]

theorem complexify_map (U : ℝ[X] →ₗ[ℝ] ℝ) (g : ℝ[X]) :
    complexify U (g.map Complex.ofRealHom) = (U g : ℂ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, Complex.ofReal_add]
  | monomial m a =>
    rw [Polynomial.map_monomial, complexify_monomial, ← smul_X_eq_monomial, map_smul, smul_eq_mul,
      Complex.ofReal_mul]
    simp

theorem complexify_smul_map (U : ℝ[X] →ₗ[ℝ] ℝ) (a : ℂ) (g : ℝ[X]) :
    complexify U (a • g.map Complex.ofRealHom) = a * (U g : ℂ) := by
  rw [map_smul, complexify_map, smul_eq_mul]

theorem Bpoly_map (n : ℕ) : (Bpoly n : ℝ[X]).map Complex.ofRealHom = Bpoly n := by
  simp [Bpoly, Polynomial.map_prod]

theorem complexify_finitePearson : ComplexifyProp := by
  intro n U ⟨⟨p, hp0, hp⟩, hodd, hpear⟩
  refine ⟨complexify U, ⟨⟨p.map Complex.ofRealHom, Polynomial.map_ne_zero hp0, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
    | monomial m a =>
      have e : p.map Complex.ofRealHom * monomial m a =
          a • (p * X ^ m).map Complex.ofRealHom := by
        rw [← smul_X_eq_monomial, mul_smul_comm, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X]
      rw [e, complexify_smul_map, hp, Complex.ofReal_zero, mul_zero]
  · intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [Polynomial.add_comp, map_add, map_add, hf, hg, neg_add]
    | monomial m a =>
      have e1 : (monomial m a).comp (-X) =
          a • (((X : ℝ[X]) ^ m).comp (-X)).map Complex.ofRealHom := by
        rw [← smul_X_eq_monomial, Polynomial.smul_comp]
        congr 1
        simp
      have e2 : monomial m a = a • ((X : ℝ[X]) ^ m).map Complex.ofRealHom := by
        rw [Polynomial.map_pow, Polynomial.map_X, smul_X_eq_monomial]
      rw [e1, e2, complexify_smul_map, complexify_smul_map, hodd, Complex.ofReal_neg, mul_neg]
  · intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [Polynomial.add_comp, mul_add, map_add, hf, hg, add_zero]
    | monomial m a =>
      have e : (Bpoly n : ℂ[X]) * (monomial m a).comp ((X + 1) ^ 2) =
          a • ((Bpoly n : ℝ[X]) * ((X : ℝ[X]) ^ m).comp ((X + 1) ^ 2)).map Complex.ofRealHom := by
        rw [← smul_X_eq_monomial, Polynomial.smul_comp, mul_smul_comm]
        congr 1
        rw [Polynomial.map_mul, Bpoly_map]
        simp
      rw [e, complexify_smul_map, hpear, Complex.ofReal_zero, mul_zero]
  · intro j
    simp only [liftedInitialMoments]
    have e : (X * expand ℂ 2 (X ^ j.val) : ℂ[X]) =
        (X * expand ℝ 2 (X ^ j.val)).map Complex.ofRealHom := by
      simp
    rw [e, complexify_map]

end Complexify

end Beta38.Rank.PE
