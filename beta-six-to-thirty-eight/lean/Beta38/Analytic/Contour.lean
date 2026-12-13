module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Contour.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.ContourDecay
public import Beta38.Analytic.WeightKer

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial MeasureTheory Set Filter Topology

def fC (n : ℕ) (P : ℝ[X]) (z : ℂ) : ℂ := wC n z * aeval (z ^ 2) P

lemma profileA_le (i : Fin 34) : profileA i ≤ 557 := by
  revert i; decide

lemma aN_le (n : ℕ) (i : Fin 34) : aN n i ≤ 557 * n := by
  unfold aN; exact Nat.mul_le_mul_right n (profileA_le i)

lemma sum_profileA : ∑ i, profileA i = 17979 := by
  simp [Fin.sum_univ_succ, profileA]

lemma denC_eval (n : ℕ) (z : ℂ) : (denPoly n : ℂ[X]).eval z =
    ∏ i, ∏ j ∈ Finset.range (aN n i), (z ^ 2 - ((j : ℂ) + 1 / 2) ^ 2) := by
  simp [denPoly, Dhpoly, eval_prod]

lemma denC_root (n : ℕ) {z : ℂ} (hz : (denPoly n : ℂ[X]).eval z = 0) :
    z.im = 0 ∧ z.re < 557 * n := by
  rw [denC_eval, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  rw [Finset.prod_eq_zero_iff] at hi
  obtain ⟨j, hj, h⟩ := hi
  have hj' : j < aN n i := Finset.mem_range.1 hj
  have hjr : (j : ℝ) + 1 / 2 < 557 * n := by
    have h1 : j + 1 ≤ 557 * n := (Nat.succ_le_of_lt hj').trans (aN_le n i)
    have h2 : (j : ℝ) + 1 ≤ 557 * n := by exact_mod_cast h1
    linarith
  have hf : (z - ((j : ℂ) + 1 / 2)) * (z + ((j : ℂ) + 1 / 2)) = 0 := by
    rw [← h]; ring
  rcases mul_eq_zero.1 hf with h1 | h1
  · have hz : z = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by
      rw [sub_eq_zero] at h1; rw [h1]; push_cast; ring
    rw [hz, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hjr⟩
  · have hz : z = ((-((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
      rw [add_eq_zero_iff_eq_neg] at h1; rw [h1]; push_cast; ring
    rw [hz, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith

lemma denC_ne_zero_of_re (n : ℕ) {z : ℂ} (hz : 557 * (n : ℝ) ≤ z.re) :
    (denPoly n : ℂ[X]).eval z ≠ 0 := fun h => by
  have := (denC_root n h).2; linarith

lemma denC_ne_zero_of_im (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (denPoly n : ℂ[X]).eval z ≠ 0 := fun h => by
  have := (denC_root n h).1; linarith

lemma differentiableAt_wC (n : ℕ) {z : ℂ} (hz : (denPoly n : ℂ[X]).eval z ≠ 0) :
    DifferentiableAt ℂ (wC n) z := by
  unfold wC
  exact (differentiableAt_const _).mul
    ((Polynomial.differentiableAt _).div (Polynomial.differentiableAt _) hz)

lemma differentiableAt_fC (n : ℕ) (P : ℝ[X]) {z : ℂ} (hz : (denPoly n : ℂ[X]).eval z ≠ 0) :
    DifferentiableAt ℂ (fC n P) z := by
  have h2 : DifferentiableAt ℂ (fun w : ℂ => aeval (w ^ 2) P) z :=
    (Polynomial.differentiableAt_aeval (q := P)).comp z (differentiableAt_pow 2)
  exact (differentiableAt_wC n hz).mul h2

lemma numC_conj (n : ℕ) (z : ℂ) : (numPoly n : ℂ[X]).eval ((starRingEnd ℂ) z) =
    (starRingEnd ℂ) ((numPoly n : ℂ[X]).eval z) := by
  simp [numPoly, Dpoly, eval_prod, map_prod]

lemma denC_conj (n : ℕ) (z : ℂ) : (denPoly n : ℂ[X]).eval ((starRingEnd ℂ) z) =
    (starRingEnd ℂ) ((denPoly n : ℂ[X]).eval z) := by
  simp [denPoly, Dhpoly, eval_prod, map_prod, map_ofNat]

lemma aeval_conj (P : ℝ[X]) (w : ℂ) : aeval ((starRingEnd ℂ) w) P = (starRingEnd ℂ) (aeval w P) := by
  have := Polynomial.aeval_algHom_apply (Complex.conjAe.toAlgHom) w P
  simpa using this

lemma fC_conj (n : ℕ) (P : ℝ[X]) (z : ℂ) :
    fC n P ((starRingEnd ℂ) z) = (starRingEnd ℂ) (fC n P z) := by
  unfold fC wC
  rw [numC_conj, denC_conj, ← map_pow, aeval_conj]
  simp only [map_mul, map_div₀, map_ratCast]

lemma numC_ofReal (n : ℕ) (x : ℝ) :
    (numPoly n : ℂ[X]).eval (x : ℂ) = (((numPoly n : ℝ[X]).eval x : ℝ) : ℂ) := by
  simp [numPoly, Dpoly, eval_prod]

lemma denC_ofReal (n : ℕ) (x : ℝ) :
    (denPoly n : ℂ[X]).eval (x : ℂ) = (((denPoly n : ℝ[X]).eval x : ℝ) : ℂ) := by
  simp [denPoly, Dhpoly, eval_prod]

lemma aeval_ofReal_sq (P : ℝ[X]) (x : ℝ) : aeval ((x : ℂ) ^ 2) P = ((P.eval (x ^ 2) : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (x ^ 2) P
  simpa using this

lemma fC_ofReal (n : ℕ) (P : ℝ[X]) (x : ℝ) : fC n P (x : ℂ) = ((testFn n P x : ℝ) : ℂ) := by
  unfold fC wC testFn
  rw [numC_ofReal, denC_ofReal, aeval_ofReal_sq]
  push_cast
  ring

lemma testFn_eq (n : ℕ) (P : ℝ[X]) : testFn n P = fun x : ℝ => (fC n P x).re := by
  funext x; rw [fC_ofReal, Complex.ofReal_re]

lemma differentiableOn_fC (n : ℕ) (P : ℝ[X]) :
    DifferentiableOn ℂ (fC n P) {z : ℂ | 557 * (n : ℝ) < z.re} := fun _ hz =>
  (differentiableAt_fC n P (denC_ne_zero_of_re n (le_of_lt hz))).differentiableWithinAt

lemma iteratedDeriv_testFn (n : ℕ) (P : ℝ[X]) {x : ℝ} (hx : 557 * (n : ℝ) < x) :
    iteratedDeriv 4 (testFn n P) x = (deriv (deriv (deriv (deriv (fC n P)))) (x : ℂ)).re := by
  set U := {z : ℂ | 557 * (n : ℝ) < z.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fC n P) U := differentiableOn_fC n P
  have hr (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k (fC n P)) U ∧
      ∀ t : ℝ, 557 * (n : ℝ) < t → iteratedDeriv k (testFn n P) t =
        (iteratedDeriv k (fC n P) (t : ℂ)).re := by
    induction k with
    | zero => simpa [testFn_eq] using hd
    | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      refine ⟨ih.1.deriv hU, fun t ht => ?_⟩
      have hev : iteratedDeriv k (testFn n P) =ᶠ[𝓝 t] fun x : ℝ =>
          (iteratedDeriv k (fC n P) (x : ℂ)).re := by
        filter_upwards [Ioi_mem_nhds ht] with x h using ih.2 x h
      rw [hev.deriv_eq]
      exact ((ih.1.differentiableAt (hU.mem_nhds (show (t : ℂ) ∈ U by
        simpa [hUdef] using ht))).hasDerivAt.real_of_complex).deriv
  rw [(hr 4).2 x hx]
  congr 1
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, show (3 : ℕ) = 2 + 1 from rfl,
    iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

lemma natDegree_numC_le (n : ℕ) : (numPoly n : ℂ[X]).natDegree ≤ 5 * (2 * bN n + 1) := by
  unfold numPoly
  refine natDegree_pow_le.trans ?_
  refine Nat.mul_le_mul_left 5 ?_
  unfold Dpoly
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ j ∈ Finset.Icc (-(bN n : ℤ)) (bN n), (X + C (j : ℂ)).natDegree ≤ 1 := fun j _ =>
    (natDegree_X_add_C _).le
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
  omega

lemma natDegree_denC (n : ℕ) : (denPoly n : ℂ[X]).natDegree = 35958 * n := by
  unfold denPoly Dhpoly
  have hm : ∀ (a : ℕ), ∀ j ∈ Finset.range a, (X ^ 2 - C (((j : ℂ) + 1 / 2) ^ 2)).Monic :=
    fun a j _ => monic_X_pow_sub_C _ (by norm_num)
  have hm2 : ∀ i ∈ (Finset.univ : Finset (Fin 34)),
      (∏ j ∈ Finset.range (aN n i), (X ^ 2 - C (((j : ℂ) + 1 / 2) ^ 2))).Monic :=
    fun i _ => monic_prod_of_monic _ _ (hm _)
  rw [natDegree_prod_of_monic _ _ hm2]
  simp_rw [natDegree_prod_of_monic _ _ (hm _), natDegree_X_pow_sub_C]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, aN]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_profileA]
  ring

lemma denC_ne_zero (n : ℕ) : (denPoly n : ℂ[X]) ≠ 0 := by
  intro h
  have := denC_ne_zero_of_im n (z := I) (by simp)
  rw [h, eval_zero] at this
  exact this rfl

lemma norm_aeval_le (P : ℝ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ,
    ‖aeval (z ^ 2) P‖ ≤ K * (1 + ‖z‖) ^ (2 * P.natDegree) := by
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQ
  have hdeg : Q.natDegree = P.natDegree := natDegree_map _
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖, by positivity, fun z => ?_⟩
  have e : aeval (z ^ 2) P = Q.eval (z ^ 2) := by rw [hQ, eval_map_algebraMap]
  rw [e]
  refine (norm_eval_le_poly Q (z ^ 2)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hdeg, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [norm_pow]
  nlinarith [norm_nonneg z]

theorem fC_decays (n : ℕ) (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    Decays (fC n P) (557 * (n : ℝ) + 1) := by
  obtain ⟨ε, hε, hden⟩ := exists_norm_eval_ge (denC_ne_zero n)
    (c₁ := 557 * (n : ℝ)) (c := 557 * (n : ℝ) + 1) (by linarith)
    (fun z hz => (denC_root n hz).2.le)
  obtain ⟨KP, hKP, hPb⟩ := norm_aeval_le P
  set Kn := ∑ i ∈ Finset.range ((numPoly n : ℂ[X]).natDegree + 1), ‖(numPoly n : ℂ[X]).coeff i‖
  have hKn : 0 ≤ Kn := by positivity
  set N0 := ‖((normConst n : ℚ) : ℂ)‖
  refine ⟨N0 * Kn * KP / ε, by positivity, fun z hz => ?_⟩
  set u := 1 + ‖z‖ with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith [norm_nonneg z]
  have hu0 : 0 < u := by linarith
  have hD := hden z hz
  rw [natDegree_denC] at hD
  have hA := norm_eval_le_poly (numPoly n : ℂ[X]) z
  have hB := hPb z
  have hQpos : 0 < ‖(denPoly n : ℂ[X]).eval z‖ := lt_of_lt_of_le (by positivity) hD
  have hdn := natDegree_numC_le n
  have hexp : (numPoly n : ℂ[X]).natDegree + 2 * P.natDegree + 2 ≤ 35958 * n := by
    unfold bN Nn at *; omega
  have hpow : u ^ (numPoly n : ℂ[X]).natDegree * u ^ (2 * P.natDegree) * u ^ 2 ≤ u ^ (35958 * n) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hu1 hexp
  unfold fC wC
  rw [norm_mul, norm_mul, norm_div]
  rw [le_div_iff₀ (by positivity)]
  have hAB : ‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖ ≤
      Kn * KP * (u ^ (numPoly n : ℂ[X]).natDegree * u ^ (2 * P.natDegree)) := by
    calc ‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖
        ≤ (Kn * u ^ (numPoly n : ℂ[X]).natDegree) * (KP * u ^ (2 * P.natDegree)) :=
          mul_le_mul hA hB (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have key : N0 * (‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖) * u ^ 2 ≤
      N0 * Kn * KP / ε * ‖(denPoly n : ℂ[X]).eval z‖ := by
    have h1 : N0 * (‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖) * u ^ 2 ≤
        N0 * Kn * KP * u ^ (35958 * n) := by
      have := mul_le_mul_of_nonneg_left hAB (norm_nonneg ((normConst n : ℚ) : ℂ))
      have h3 := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ N0 * Kn * KP by positivity)
      calc N0 * (‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖) * u ^ 2
          ≤ N0 * (Kn * KP * (u ^ (numPoly n : ℂ[X]).natDegree * u ^ (2 * P.natDegree))) * u ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = N0 * Kn * KP * (u ^ (numPoly n : ℂ[X]).natDegree * u ^ (2 * P.natDegree) * u ^ 2) := by
            ring
        _ ≤ N0 * Kn * KP * u ^ (35958 * n) := h3
    have h2 : N0 * Kn * KP * u ^ (35958 * n) ≤ N0 * Kn * KP / ε * ‖(denPoly n : ℂ[X]).eval z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      have := mul_le_mul_of_nonneg_left hD (show 0 ≤ N0 * Kn * KP by positivity)
      linarith
    exact h1.trans h2
  calc N0 * (‖(numPoly n : ℂ[X]).eval z‖ / ‖(denPoly n : ℂ[X]).eval z‖) * ‖aeval (z ^ 2) P‖ * u ^ 2
      = N0 * (‖(numPoly n : ℂ[X]).eval z‖ * ‖aeval (z ^ 2) P‖) * u ^ 2 /
          ‖(denPoly n : ℂ[X]).eval z‖ := by
        field_simp
    _ ≤ N0 * Kn * KP / ε := by
        rw [div_le_iff₀ hQpos]; exact key

lemma gam_eq (n : ℕ) (y : ℝ) : gam n y =
    ((((bN n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * ((Mr n : ℂ) * ((eta : ℂ) + I)) := by
  simp only [gam, zPt, Mr, bN]
  push_cast
  ring

lemma gam_re (n : ℕ) (y : ℝ) : (gam n y).re = 1000 * n * (1 + 6 * y) + 1 / 2 := by
  simp [gam, zPt, eta, Mr]

lemma gam_im (n : ℕ) (y : ℝ) : (gam n y).im = 1000 * n * y := by
  simp [gam, zPt, eta, Mr]

lemma sin_pi_gam_ne_zero (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Complex.sin (Real.pi * gam n y) ≠ 0 := by
  intro h
  have e := norm_sin_pi_gam_sq n y
  rw [h, norm_zero] at e
  have ht : 0 ≤ Real.pi * Mr n * y := by have := Mr_nonneg n; positivity
  have h1 := exp_div_ten_sq_le _ ht
  have h2 : 0 < (Real.exp (Real.pi * Mr n * y) / 10) ^ 2 := by positivity
  rw [← e] at h1
  norm_num at h1

lemma continuousOn_dens (n : ℕ) : ContinuousOn (dens n) (Ici 0) := by
  intro y hy
  have hy0 : (0 : ℝ) ≤ y := hy
  have hgc : Continuous (gam n) := by unfold gam zPt; fun_prop
  have hre : 557 * (n : ℝ) ≤ (gam n y).re := by
    rw [gam_re]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have h1 : ContinuousAt (fun y => wC n (gam n y)) y :=
    ContinuousAt.comp (g := wC n) (differentiableAt_wC n (denC_ne_zero_of_re n hre)).continuousAt
      hgc.continuousAt
  have h2 : ContinuousAt (fun y => ker4 (gam n y)) y :=
    ContinuousAt.comp (g := ker4) (differentiableAt_ker4 (sin_pi_gam_ne_zero n hy0)).continuousAt
      hgc.continuousAt
  exact ((h1.mul h2).mul continuousAt_const).continuousWithinAt

lemma integrand_eq (n : ℕ) (P : ℝ[X]) (y : ℝ) :
    fC n P (((((bN n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * ((Mr n : ℂ) * ((eta : ℂ) + I))) *
        ker4 (((((bN n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * ((Mr n : ℂ) * ((eta : ℂ) + I))) *
        ((Mr n : ℂ) * ((eta : ℂ) + I)) =
      aeval (gam n y ^ 2) P * dens n y := by
  rw [← gam_eq]
  unfold fC dens
  ring

theorem integrableOn_integrand (n : ℕ) (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ 2 * Nn n) :
    IntegrableOn (fun y : ℝ => aeval (gam n y ^ 2) P * dens n y) (Ioi 0) := by
  obtain ⟨C0, hC0, hb⟩ := fC_decays n hn P hP
  set V := ‖(Mr n : ℂ) * ((eta : ℂ) + I)‖
  have hcont : ContinuousOn (fun y : ℝ => aeval (gam n y ^ 2) P * dens n y) (Ioi 0) := by
    have hgc : Continuous (gam n) := by unfold gam zPt; fun_prop
    have ha : Continuous (fun y => aeval (gam n y ^ 2) P) :=
      (Polynomial.differentiable_aeval (q := P)).continuous.comp (hgc.pow 2)
    exact ha.continuousOn.mul ((continuousOn_dens n).mono Ioi_subset_Ici_self)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (C0 * 10000000000 * V)).integrableOn)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun y hy => ?_))
  have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
  have hre : 557 * (n : ℝ) + 1 ≤ (gam n y).re := by rw [gam_re]; nlinarith
  have hf := hb (gam n y) hre
  have hk := norm_ker4_gam_le n y hy0
  have hexp : Real.exp (-(Real.pi * Mr n * y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (mul_nonneg Real.pi_pos.le (Mr_nonneg n)) hy0
    linarith
  have hg : 1 + y ^ 2 ≤ (1 + ‖gam n y‖) ^ 2 := by
    have h1 : y ≤ ‖gam n y‖ := by
      have := Complex.abs_im_le_norm (gam n y)
      rw [gam_im, abs_of_nonneg (by positivity)] at this
      nlinarith
    nlinarith
  have hf' : ‖fC n P (gam n y)‖ ≤ C0 * (1 + y ^ 2)⁻¹ := by
    refine hf.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC0 (by positivity) hg
  have heq : aeval (gam n y ^ 2) P * dens n y =
      fC n P (gam n y) * ker4 (gam n y) * ((Mr n : ℂ) * ((eta : ℂ) + I)) := by
    unfold fC dens; ring
  rw [heq, norm_mul, norm_mul]
  have hk' : ‖ker4 (gam n y)‖ ≤ 10000000000 := by nlinarith
  calc ‖fC n P (gam n y)‖ * ‖ker4 (gam n y)‖ * V ≤ (C0 * (1 + y ^ 2)⁻¹) * 10000000000 * V := by
        gcongr
    _ = C0 * 10000000000 * V * (1 + y ^ 2)⁻¹ := by ring

theorem densContinuous : DensContinuousStmt := fun n _ => continuousOn_dens n

theorem contourIdentity : ContourIdentityStmt := by
  intro n hn
  refine ⟨(((1 / (24 * Real.pi) : ℝ) : ℂ) * I), ?_, fun P hP => ?_⟩
  · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hint := integrableOn_integrand n hn P hP
  refine ⟨hint, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMpos : 0 < Mr n := by unfold Mr; positivity
  have hint' : IntegrableOn (fun y : ℝ =>
      fC n P (((((bN n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * ((Mr n : ℂ) * ((eta : ℂ) + I))) *
        ker4 (((((bN n : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * ((Mr n : ℂ) * ((eta : ℂ) + I))) *
        ((Mr n : ℂ) * ((eta : ℂ) + I))) (Ioi 0) := by
    simp only [integrand_eq]; exact hint
  have hup : DifferentiableOn ℂ (fC n P) {z : ℂ | 0 < z.im} := fun _ hz =>
    (differentiableAt_fC n P (denC_ne_zero_of_im n hz)).differentiableWithinAt
  have hN : 557 * (n : ℝ) + 1 + 1 / 2 ≤ ((bN n : ℕ) : ℝ) := by
    unfold bN; push_cast; linarith
  have hS := hasSum_alt_ray (differentiableOn_fC n P) (by linarith : 557 * (n : ℝ) < 557 * n + 1)
    (fC_decays n hn P hP) (bN n) hN hMpos (by norm_num [eta] : (0 : ℝ) ≤ eta) (fC_conj n P) hup hint'
  simp only [integrand_eq] at hS
  have hR := ((Complex.hasSum_iff _ _).1 hS).1
  rw [Complex.ofReal_re] at hR
  rw [← hR.tsum_eq]
  unfold F
  refine tsum_congr (fun r => ?_)
  have hx : 557 * (n : ℝ) < (((r + bN n + 1 : ℕ) : ℕ) : ℝ) := by
    unfold bN; push_cast
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  rw [iteratedDeriv_testFn n P hx, Complex.ofReal_natCast]
  rw [show ((-1 : ℂ) ^ (r + bN n + 1)) = (((-1 : ℝ) ^ (r + bN n + 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.div_ofNat_re]

end Beta38.Analytic.CO
