module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/CoreMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Contour
public import Beta38.Analytic.Weight
public import Beta38.Analytic.RootBasis
public import Beta38.Analytic.BasisChange
public import Beta38.Analytic.Riemann
public import Beta38.Analytic.LinAlg

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial MeasureTheory Set Filter Topology

theorem log_factorial_ge (k : ℕ) : (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := Stirling.le_log_factorial_stirling (n := k) hk.ne'
    have h1 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith

theorem log_factorial_le (k : ℕ) : Real.log (k.factorial) ≤ k * Real.log k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow k

theorem mul_log_two_add_le (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * Real.log (2 + y) ≤ a * Real.log (a + 1) + 2 + y := by
  have hm : 0 < a + 1 := by linarith
  have hx : 0 < 2 + y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at h
  have h2 : a * ((2 + y) / (a + 1)) ≤ 2 + y := by
    rw [mul_div_assoc', div_le_iff₀ hm]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h ha]

theorem one_le_Mr' (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Mr n := by
  unfold Mr
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem div_Mr_mem (n j : ℕ) (hn : 1 ≤ n) (hj : j < Nn n) : (j : ℝ) / Mr n ∈ Icc 0 Cc := by
  have hM : 0 < Mr n := by linarith [one_le_Mr' n hn]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hM]
  have : (j : ℝ) ≤ 4700 * n := by
    have : j ≤ 4700 * n := by unfold Nn at hj; omega
    exact_mod_cast this
  unfold Mr Cc; linarith

theorem sum_embedding_le {N k : ℕ} (f : Fin N → ℝ) (lam : ℝ) (hf : ∀ j, -lam ≤ f j)
    (r : Fin k ↪ Fin N) : ∑ i, f (r i) ≤ ∑ j, f j + ((N - k : ℕ) : ℝ) * lam := by
  classical
  have hS : ∑ i, f (r i) = ∑ j ∈ Finset.univ.map r, f j := by simp
  have hpart := Finset.sum_sdiff (s₁ := Finset.univ.map r) (s₂ := Finset.univ) (f := f)
    (Finset.subset_univ _)
  have hcard : (Finset.univ \ Finset.univ.map r).card = N - k := by
    rw [Finset.card_sdiff]; simp
  have hlow : -(((N - k : ℕ) : ℝ) * lam) ≤ ∑ j ∈ Finset.univ \ Finset.univ.map r, f j := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ Finset.univ.map r) f (-lam)
      (fun j _ => hf j)
    rw [hcard, nsmul_eq_mul] at this
    linarith
  linarith

theorem integral_slog (C : ℝ) (hC : 0 ≤ C) :
    ∫ s in (0 : ℝ)..C, s * Real.log (2 * s) = C ^ 2 * Real.log (2 * C) / 2 - C ^ 2 / 4 := by
  have hcont : Continuous fun s : ℝ => s * Real.log (2 * s) := by
    have : (fun s : ℝ => s * Real.log (2 * s)) =
        fun s => ((2 * s) * Real.log (2 * s)) / 2 := by funext s; ring
    rw [this]
    exact (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const _
  have hFc : Continuous fun s : ℝ => s * ((2 * s) * Real.log (2 * s)) / 4 - s ^ 2 / 4 :=
    ((continuous_id.mul (Real.continuous_mul_log.comp (continuous_const.mul continuous_id))).div_const
      _).sub ((continuous_id.pow 2).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hC hFc.continuousOn
    (f := fun s : ℝ => s * ((2 * s) * Real.log (2 * s)) / 4 - s ^ 2 / 4)
    (fun x hx => ?_) (hcont.intervalIntegrable _ _)]
  · simp; ring
  · have hx0 : 0 < x := hx.1
    have h2x : (2 : ℝ) * x ≠ 0 := (mul_pos two_pos hx0).ne'
    have h2 : HasDerivAt (fun s : ℝ => Real.log (2 * s)) (2 * 1 / (2 * x)) x :=
      ((hasDerivAt_id' x).const_mul 2).log h2x
    have h3 : HasDerivAt (fun s : ℝ => s * ((2 * s) * Real.log (2 * s))) _ x :=
      (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_mul 2).mul h2)
    have h4 : HasDerivAt (fun s : ℝ => s * ((2 * s) * Real.log (2 * s)) / 4 - s ^ 2 / 4) _ x :=
      (h3.div_const 4).sub ((hasDerivAt_pow 2 x).div_const 4)
    convert h4 using 1
    field_simp
    ring

theorem integral_g (V : ℝ → ℝ) (hV : ContinuousOn V (Icc 0 Cc)) :
    ∫ s in (0 : ℝ)..Cc, (V s - 4 * (s * Real.log (2 * s)) + 4 * s) = exponent V := by
  have hC : (0 : ℝ) ≤ Cc := by norm_num [Cc]
  have hVi : IntervalIntegrable V volume 0 Cc := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hC]
  have hcont : Continuous fun s : ℝ => s * Real.log (2 * s) := by
    have : (fun s : ℝ => s * Real.log (2 * s)) =
        fun s => ((2 * s) * Real.log (2 * s)) / 2 := by funext s; ring
    rw [this]
    exact (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const _
  have h1 : IntervalIntegrable (fun s : ℝ => 4 * (s * Real.log (2 * s))) volume 0 Cc :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ => 4 * s) volume 0 Cc :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hVi.sub h1) h2, intervalIntegral.integral_sub hVi h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_slog Cc hC,
    integral_id]
  unfold exponent
  ring

theorem row_integral_bound {ι : Type} [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (V : ℝ → ℝ) (Lb : ℝ)
    (hw0 : ∀ s l, 0 ≤ w s l) (hw1 : ∀ s, ∑ l, w s l = 1) (hlb : ∀ s ∈ Icc 0 Cc, Lb ≤ V s)
    (h81 : ∀ s ∈ Icc 0 Cc, ∀ y : ℝ, 0 ≤ y →
      Gfun y - Real.pi * y + s * potential ξ (w s) (zPt y ^ 2) ≤ V s) :
    ∃ Ad K₁ : ℝ, 0 ≤ Ad ∧ 1 ≤ K₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j < Nn n →
      IntegrableOn (fun y => ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖ ≤
        Real.exp (Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
          2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n)) * K₁ := by
  obtain ⟨Ad, hAd0, hd⟩ := densBound
  obtain ⟨Ae, he⟩ := etBound ι ξ w hw0 hw1
  obtain ⟨c, hc⟩ := lhsGrowth ι ξ w hw0 hw1
  set a : ℝ := |c| + 2 * |Ae| + Ad with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  set β : ℝ := -Lb + |c| + 2 * |Ae| + Ad with hβ
  set K₀ : ℝ := Real.exp (β + a * Real.log (a + 1) + 2) with hK₀
  have hπ1 : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hexpint : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi - 1) * y)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hπ1
  set I₁ : ℝ := ∫ y in Ioi (0 : ℝ), Real.exp (-(Real.pi - 1) * y) with hI₁
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi (fun y _ => (Real.exp_pos _).le)
  have hK₀0 : 0 < K₀ := Real.exp_pos _
  refine ⟨Ad, K₀ * I₁ + 1, hAd0, by nlinarith, ?_⟩
  intro n hn j hj
  have hM1 := one_le_Mr' n hn
  have hMpos : 0 < Mr n := by linarith
  set s : ℝ := (j : ℝ) / Mr n with hs_def
  have hs : s ∈ Icc 0 Cc := div_Mr_mem n j hn hj
  set main : ℝ := Mr n * V s + 4 * j * Real.log (Mr n) - 2 * Real.log ((2 * j).factorial) +
    Ad * Real.log (Mr n) with hmain
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖ ≤
      Real.exp main * K₀ * Real.exp (-(Real.pi - 1) * y) := by
    intro y hy
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    have h1 := he n hn j hj y hy0
    have h2 := hd n hn y hy0
    have hL1 := h81 s hs y hy0
    have hL2 := hc s hs y hy0
    have hlog : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
    have hjs : (j : ℝ) * potential ξ (w s) (zPt y ^ 2) =
        Mr n * (s * potential ξ (w s) (zPt y ^ 2)) := by
      rw [hs_def]; field_simp
    have hprod : 0 ≤ (Mr n - 1) *
        (V s - (Gfun y - Real.pi * y + s * potential ξ (w s) (zPt y ^ 2))) :=
      mul_nonneg (by linarith) (by linarith)
    have hlb' := hlb s hs
    have hca : c * Real.log (2 + y) ≤ |c| * Real.log (2 + y) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hlog
    have hAe : Ae * Real.log (2 + y) ≤ |Ae| * Real.log (2 + y) :=
      mul_le_mul_of_nonneg_right (le_abs_self Ae) hlog
    have hal := mul_log_two_add_le a y ha0 hy0
    have hal' : a * Real.log (2 + y) =
        |c| * Real.log (2 + y) + 2 * (|Ae| * Real.log (2 + y)) + Ad * Real.log (2 + y) := by
      rw [ha]; ring
    have hcabs := le_abs_self c
    have hAabs := le_abs_self Ae
    have hlogK : Real.log K₀ = β + a * Real.log (a + 1) + 2 := by rw [hK₀, Real.log_exp]
    have hs' : (j : ℝ) / Mr n = s := rfl
    rw [hs'] at h1
    calc ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖
        ≤ (Real.exp (2 * j * Real.log (Mr n) - Real.log ((2 * j).factorial) +
            (j / 2) * potential ξ (w s) (zPt y ^ 2) + Ae * Real.log (2 + y) + Ae)) ^ 2 *
          Real.exp (Mr n * (Gfun y - Real.pi * y) + Ad * Real.log (Mr n) +
            Ad * Real.log (2 + y) + Ad) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (by positivity)
      _ = Real.exp (2 * (2 * j * Real.log (Mr n) - Real.log ((2 * j).factorial) +
            (j / 2) * potential ξ (w s) (zPt y ^ 2) + Ae * Real.log (2 + y) + Ae) +
          (Mr n * (Gfun y - Real.pi * y) + Ad * Real.log (Mr n) +
            Ad * Real.log (2 + y) + Ad)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (main + Real.log K₀ + (-(Real.pi - 1) * y)) := by
          apply Real.exp_le_exp.mpr
          rw [hlogK, hmain, hβ]
          nlinarith
      _ = Real.exp main * K₀ * Real.exp (-(Real.pi - 1) * y) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hK₀0]
  have hcontE : Continuous fun y : ℝ => aeval (gam n y ^ 2) (Et ξ w n j) := by
    have : Continuous fun y : ℝ => gam n y := by unfold gam zPt; fun_prop
    exact (Polynomial.continuous_aeval _).comp (this.pow 2)
  have hdc : ContinuousOn (dens n) (Ioi 0) := (densContinuous n hn).mono Ioi_subset_Ici_self
  have hmeas : AEStronglyMeasurable
      (fun y => ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖) (volume.restrict (Ioi 0)) :=
    ((hcontE.norm.pow 2).continuousOn.mul hdc.norm).aestronglyMeasurable measurableSet_Ioi
  have hbint : IntegrableOn (fun y : ℝ => Real.exp main * K₀ * Real.exp (-(Real.pi - 1) * y))
      (Ioi 0) := hexpint.const_mul _
  have hI : IntegrableOn (fun y => ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖) (Ioi 0) := by
    refine Integrable.mono' hbint hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt y hy
  refine ⟨hI, ?_⟩
  calc ∫ y in Ioi (0 : ℝ), ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖
      ≤ ∫ y in Ioi (0 : ℝ), Real.exp main * K₀ * Real.exp (-(Real.pi - 1) * y) :=
        setIntegral_mono_on hI hbint measurableSet_Ioi hpt
    _ = Real.exp main * K₀ * I₁ := by rw [integral_const_mul]
    _ ≤ Real.exp main * (K₀ * I₁ + 1) := by
        have := Real.exp_pos main
        nlinarith

theorem minor_bound {ι : Type} [Fintype ι] (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (V : ℝ → ℝ) (Lb : ℝ)
    (hw0 : ∀ s l, 0 ≤ w s l) (hw1 : ∀ s, ∑ l, w s l = 1) (hlb : ∀ s ∈ Icc 0 Cc, Lb ≤ V s)
    (Ad K₁ : ℝ) (hAd0 : 0 ≤ Ad) (hK₁ : 1 ≤ K₁)
    (hrow : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j < Nn n →
      IntegrableOn (fun y => ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ ^ 2 * ‖dens n y‖ ≤
        Real.exp (Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
          2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n)) * K₁)
    (n : ℕ) (hn : 1 ≤ n) (rows cols : Fin (Kn n) ↪ Fin (Nn n)) :
    |((Hmat n).submatrix rows cols).det| ≤
      (Kn n).factorial *
        Real.exp ((∑ j ∈ Finset.range (Nn n), (Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
          2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n) + Real.log K₁)) +
          20 * ((Mr n * |Lb| + 4 * (Nn n) * Real.log (2 * Nn n)) / 2)) *
        (transferFactor (Nn n) (Kn n) (Nn n) ((Nn n : ℝ) ^ 4 * (1 + ∑ l, ‖ξ l‖))) ^ 2 := by
  classical
  have hM1 := one_le_Mr' n hn
  have hMpos : 0 < Mr n := by linarith
  have hlogM : 0 ≤ Real.log (Mr n) := Real.log_nonneg hM1
  have hN1 : 1 ≤ Nn n := by unfold Nn; omega
  have hKN : Nn n - Kn n = 10 := by unfold Nn Kn; omega
  obtain ⟨κ, hκ, hid⟩ := contourIdentity n hn
  obtain ⟨T, hT, hTb, hTE⟩ := basisChange ι ξ w hw0 hw1 n hn
  -- the matrix in the root-measure basis
  set Ht : Matrix (Fin (Nn n)) (Fin (Nn n)) ℝ := Matrix.of fun k l => F n (Et ξ w n k.val * Et ξ w n l.val) with hHt
  have hdeg : ∀ k l : Fin (Nn n), (Et ξ w n k.val * Et ξ w n l.val).natDegree ≤ 2 * Nn n := by
    intro k l
    refine (natDegree_mul_le).trans ?_
    rw [etNatDegree ι ξ w hw0 hw1, etNatDegree ι ξ w hw0 hw1]
    have := k.isLt; have := l.isLt; omega
  -- linearity of `F` on the products
  have hlin : ∀ (S : Finset (Fin (Nn n) × Fin (Nn n))) (c : Fin (Nn n) × Fin (Nn n) → ℝ),
      F n (∑ p ∈ S, c p • (Et ξ w n p.1.val * Et ξ w n p.2.val)) =
        ∑ p ∈ S, c p * F n (Et ξ w n p.1.val * Et ξ w n p.2.val) := by
    intro S c
    have hdegS : (∑ p ∈ S, c p • (Et ξ w n p.1.val * Et ξ w n p.2.val)).natDegree ≤ 2 * Nn n :=
      natDegree_sum_le_of_forall_le _ _ (fun p _ => (natDegree_smul_le _ _).trans (hdeg p.1 p.2))
    rw [(hid _ hdegS).2]
    simp_rw [fun p : Fin (Nn n) × Fin (Nn n) => (hid _ (hdeg p.1 p.2)).2]
    have hfun : (fun y : ℝ => aeval (gam n y ^ 2)
        (∑ p ∈ S, c p • (Et ξ w n p.1.val * Et ξ w n p.2.val)) * dens n y) =
        fun y => ∑ p ∈ S, (c p : ℂ) *
          (aeval (gam n y ^ 2) (Et ξ w n p.1.val * Et ξ w n p.2.val) * dens n y) := by
      funext y
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul, Complex.real_smul, mul_assoc]
    rw [hfun, integral_finsetSum S (fun p _ => ((hid _ (hdeg p.1 p.2)).1).const_mul _),
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [integral_const_mul, mul_left_comm, Complex.re_ofReal_mul]
  -- `Hmat = Tᵀ Ht T`
  have hmat : Hmat n = T.transpose * Ht * T := by
    ext i j
    have hprod : (basisE i.val : ℝ[X]) * basisE j.val =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin (Nn n) × Fin (Nn n))),
          (T p.1 i * T p.2 j) • (Et ξ w n p.1.val * Et ξ w n p.2.val) := by
      rw [hTE i, hTE j, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [smul_mul_smul_comm]
    change F n (basisE i.val * basisE j.val) = _
    rw [hprod, hlin _ (fun p => T p.1 i * T p.2 j), Finset.sum_product]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hHt, Matrix.of_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  -- row norms
  set u : Fin (Nn n) → ℝ := fun j =>
    Real.sqrt (∫ y in Ioi (0 : ℝ), ‖aeval (gam n y ^ 2) (Et ξ w n j.val)‖ ^ 2 * ‖dens n y‖) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => Real.sqrt_nonneg _
  have hentry : ∀ k l : Fin (Nn n), |Ht k l| ≤ u k * u l := by
    intro k l
    simp only [hHt, Matrix.of_apply]
    rw [(hid _ (hdeg k l)).2]
    have hcontE : ∀ m : ℕ, Continuous fun y : ℝ => aeval (gam n y ^ 2) (Et ξ w n m) := by
      intro m
      have : Continuous fun y : ℝ => gam n y := by unfold gam zPt; fun_prop
      exact (Polynomial.continuous_aeval _).comp (this.pow 2)
    have hdc : AEStronglyMeasurable (dens n) (volume.restrict (Ioi 0)) :=
      ((densContinuous n hn).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hcs := weighted_cauchy_schwarz (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun y => aeval (gam n y ^ 2) (Et ξ w n k.val))
      (fun y => aeval (gam n y ^ 2) (Et ξ w n l.val)) (dens n)
      (hcontE _).aestronglyMeasurable (hcontE _).aestronglyMeasurable hdc
      (hrow n hn k.val k.isLt).1 (hrow n hn l.val l.isLt).1
    have he : (fun y : ℝ => aeval (gam n y ^ 2) (Et ξ w n k.val * Et ξ w n l.val) * dens n y) =
        fun y => aeval (gam n y ^ 2) (Et ξ w n k.val) * aeval (gam n y ^ 2) (Et ξ w n l.val) *
          dens n y := by
      funext y; rw [map_mul]
    rw [he]
    calc |(κ * ∫ y in Ioi (0 : ℝ), aeval (gam n y ^ 2) (Et ξ w n k.val) *
            aeval (gam n y ^ 2) (Et ξ w n l.val) * dens n y).re|
        ≤ ‖κ * ∫ y in Ioi (0 : ℝ), aeval (gam n y ^ 2) (Et ξ w n k.val) *
            aeval (gam n y ^ 2) (Et ξ w n l.val) * dens n y‖ := Complex.abs_re_le_norm _
      _ ≤ 1 * ‖∫ y in Ioi (0 : ℝ), aeval (gam n y ^ 2) (Et ξ w n k.val) *
            aeval (gam n y ^ 2) (Et ξ w n l.val) * dens n y‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
      _ ≤ u k * u l := by rw [one_mul]; exact hcs
  -- the per-row exponents
  set main : ℕ → ℝ := fun j => Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
    2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n) with hmain
  set ell : Fin (Nn n) → ℝ := fun j => (main j.val + Real.log K₁) / 2 with hell
  set lam : ℝ := (Mr n * |Lb| + 4 * (Nn n) * Real.log (2 * (Nn n))) / 2 with hlam
  have hlogK : 0 ≤ Real.log K₁ := Real.log_nonneg hK₁
  have hK₁pos : 0 < K₁ := by linarith
  have hulle : ∀ j : Fin (Nn n), u j ≤ Real.exp (ell j) := by
    intro j
    have h := (hrow n hn j.val j.isLt).2
    have he : Real.exp (main j.val) * K₁ = Real.exp (ell j) ^ 2 := by
      rw [← Real.exp_log hK₁pos, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; simp only [hell]; push_cast; ring
    rw [hu]; dsimp only
    calc Real.sqrt _ ≤ Real.sqrt (Real.exp (ell j) ^ 2) := Real.sqrt_le_sqrt (by rw [← he]; exact h)
      _ = Real.exp (ell j) := Real.sqrt_sq (Real.exp_pos _).le
  have hell_low : ∀ j : Fin (Nn n), -lam ≤ ell j := by
    intro j
    have hs := div_Mr_mem n j.val hn j.isLt
    have hV := hlb _ hs
    have hf1 : Real.log ((2 * j.val).factorial) ≤ 2 * (Nn n) * Real.log (2 * (Nn n)) := by
      calc Real.log ((2 * j.val).factorial) ≤ Real.log ((2 * (Nn n)).factorial) := by
            apply Real.log_le_log (by positivity)
            exact_mod_cast Nat.factorial_le (by have := j.isLt; omega)
        _ ≤ ((2 * (Nn n) : ℕ) : ℝ) * Real.log ((2 * (Nn n) : ℕ) : ℝ) := log_factorial_le _
        _ = 2 * (Nn n) * Real.log (2 * (Nn n)) := by push_cast; ring
    have hMV : -(Mr n * |Lb|) ≤ Mr n * V (j.val / Mr n) := by
      have : -|Lb| ≤ V (j.val / Mr n) := le_trans (neg_abs_le Lb) hV
      nlinarith
    have hj4 : 0 ≤ 4 * (j.val : ℝ) * Real.log (Mr n) := by positivity
    have hAdl : 0 ≤ Ad * Real.log (Mr n) := mul_nonneg hAd0 hlogM
    rw [hell, hlam, hmain]; dsimp only
    linarith
  -- minors of `Ht`
  set Hval : ℝ := ((Kn n).factorial : ℝ) * Real.exp (2 * (∑ j : Fin (Nn n), ell j + 10 * lam)) with hHval
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have : 0 ≤ Real.log (2 * ((Nn n) : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (Nn n) := by exact_mod_cast hN1
      linarith)
    have : 0 ≤ Mr n * |Lb| := by positivity
    positivity
  have hprod_le : ∀ r : Fin (Kn n) ↪ Fin (Nn n), ∏ i, u (r i) ≤ Real.exp (∑ j : Fin (Nn n), ell j + 10 * lam) := by
    intro r
    calc ∏ i, u (r i) ≤ ∏ i, Real.exp (ell (r i)) :=
          Finset.prod_le_prod₀ (fun i _ => hu0 _) (fun i _ => hulle _)
      _ = Real.exp (∑ i, ell (r i)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ j : Fin (Nn n), ell j + 10 * lam) := by
          apply Real.exp_le_exp.mpr
          have := sum_embedding_le ell lam hell_low r
          rw [hKN] at this
          simpa using this
  have hminorHt : ∀ r c : Fin (Kn n) ↪ Fin (Nn n), |(Ht.submatrix r c).det| ≤ Hval := by
    intro r c
    have h := det_le_of_rowcol (Ht.submatrix r c) (fun i => u (r i)) (fun j => u (c j))
      (fun i => hu0 _) (fun j => hu0 _) (fun i j => hentry _ _)
    refine h.trans ?_
    rw [hHval, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show 2 * (∑ j : Fin (Nn n), ell j + 10 * lam) =
      (∑ j : Fin (Nn n), ell j + 10 * lam) + (∑ j : Fin (Nn n), ell j + 10 * lam) by ring, Real.exp_add]
    exact mul_le_mul (hprod_le r) (hprod_le c) (Finset.prod_nonneg (fun i _ => hu0 _))
      (Real.exp_pos _).le
  -- transfer
  have hD : (1 : ℝ) ≤ ((Nn n) : ℝ) ^ 4 * (1 + ∑ l, ‖ξ l‖) := by
    have h1 : (1 : ℝ) ≤ ((Nn n) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hN1)
    have h2 : (1 : ℝ) ≤ 1 + ∑ l, ‖ξ l‖ := by
      have : 0 ≤ ∑ l, ‖ξ l‖ := Finset.sum_nonneg (fun l _ => norm_nonneg _)
      linarith
    nlinarith
  have htr := gram_triangular_transfer Ht T hT ((Nn n) : ℝ) (((Nn n) : ℝ) ^ 4 * (1 + ∑ l, ‖ξ l‖)) Hval
    (Nat.cast_nonneg _) hD (by rw [hHval]; positivity) hTb hminorHt rows cols
  have hsum2 : 2 * (∑ j : Fin (Nn n), ell j + 10 * lam) =
      (∑ j ∈ Finset.range (Nn n), (main j + Real.log K₁)) + 20 * lam := by
    have h2 : ∀ j : Fin (Nn n), 2 * ell j = main j.val + Real.log K₁ := fun j => by
      simp only [hell]; ring
    rw [mul_add, Finset.mul_sum]
    simp_rw [h2]
    rw [Fin.sum_univ_eq_sum_range (fun j => main j + Real.log K₁) (Nn n)]
    ring
  rw [hmat]
  refine htr.trans (le_of_eq ?_)
  rw [hHval, hsum2]

end Beta38.Analytic.CO

namespace Beta38.Analytic.CO

open Polynomial Set Filter Topology

theorem row_term_le (M V0 : ℝ) (hM : 0 < M) (j : ℕ) :
    M * V0 + 4 * j * Real.log M - 2 * Real.log ((2 * j).factorial) ≤
      M * (V0 - 4 * ((j / M) * Real.log (2 * (j / M))) + 4 * (j / M)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hf := log_factorial_ge (2 * j)
    push_cast at hf
    have hl : Real.log (2 * (j / M)) = Real.log (2 * j) - Real.log M := by
      rw [show 2 * ((j : ℝ) / M) = (2 * j) / M by ring, Real.log_div (by positivity) hM.ne']
    have he : M * (4 * ((j / M) * Real.log (2 * (j / M)))) =
        4 * j * (Real.log (2 * j) - Real.log M) := by
      rw [hl]; field_simp
    have he2 : M * (4 * ((j : ℝ) / M)) = 4 * j := by field_simp
    have : M * (V0 - 4 * ((j / M) * Real.log (2 * (j / M))) + 4 * (j / M)) =
        M * V0 - 4 * j * (Real.log (2 * j) - Real.log M) + 4 * j := by
      rw [mul_add, mul_sub, he, he2]
    rw [this]
    nlinarith

theorem transferFactor_pos (N K : ℕ) (B D : ℝ) (hB : 0 < B) (hD : 0 < D) (hN : 1 ≤ N) :
    0 < transferFactor N K B D := by
  unfold transferFactor
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem eq_aux (M n : ℝ) (hM : M = 1000 * n) (hn : n ≠ 0) (S X Q : ℝ) :
    (M * S - M ^ 2 * X + Q) / n ^ 2 = 1000000 * ((1 / M) * S - X) + Q / n ^ 2 := by
  subst hM; field_simp; ring

theorem tendsto_log_div_nat : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  convert h using 1
  funext n
  simp

end Beta38.Analytic.CO

namespace Beta38.Analytic

open CO Polynomial Set Filter Topology

set_option maxHeartbeats 1600000 in

theorem analyticCore : AnalyticCoreProp := by
  intro ι _ ξ w V Lb hw0 hw1 hVc hlb h81
  obtain ⟨Ad, K₁, hAd0, hK₁, hrow⟩ := row_integral_bound ξ w V Lb hw0 hw1 hlb h81
  set Sξ : ℝ := 1 + ∑ l, ‖ξ l‖ with hSξ
  have hSξ1 : 1 ≤ Sξ := by
    have : 0 ≤ ∑ l, ‖ξ l‖ := Finset.sum_nonneg (fun l _ => norm_nonneg _)
    rw [hSξ]; linarith
  set g : ℝ → ℝ := fun s => V s - 4 * (s * Real.log (2 * s)) + 4 * s with hg
  set TF : ℕ → ℝ := fun n => transferFactor (Nn n) (Kn n) (Nn n) ((Nn n : ℝ) ^ 4 * Sξ) with hTF
  set Q : ℕ → ℝ := fun n => Real.log ((Kn n).factorial) + Nn n * (Ad * Real.log (Mr n)) +
    Nn n * Real.log K₁ + 20 * ((Mr n * |Lb| + 4 * (Nn n) * Real.log (2 * Nn n)) / 2) +
    2 * Real.log (TF n) with hQ
  set E : ℕ → ℝ := fun n => Mr n * ∑ j ∈ Finset.range (Nn n), g (j / Mr n) -
    Mr n ^ 2 * exponent V + Q n with hE
  refine ⟨E, ?_, ?_⟩
  · -- `E n = o(n²)`
    have hgc : ContinuousOn g (Icc 0 Cc) := by
      have hcont : Continuous fun s : ℝ => s * Real.log (2 * s) := by
        have : (fun s : ℝ => s * Real.log (2 * s)) =
            fun s => ((2 * s) * Real.log (2 * s)) / 2 := by funext s; ring
        rw [this]
        exact (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const _
      exact (hVc.sub (continuous_const.mul hcont).continuousOn).add
        (continuous_const.mul continuous_id).continuousOn
    have hR := riemannRows g hgc
    have hint := integral_g V hVc
    have h1 : Tendsto (fun n : ℕ => 1000000 * ((1 / Mr n) * ∑ j ∈ Finset.range (Nn n), g (j / Mr n) -
        exponent V)) atTop (𝓝 0) := by
      have := (hR.sub_const (∫ s in (0 : ℝ)..Cc, g s)).const_mul 1000000
      rw [sub_self, mul_zero] at this
      rw [← hint]; exact this
    -- the overhead `Q`
    set α : ℝ := 4700 * (125 + Ad) with hα
    set β' : ℝ := 85 * 4700 ^ 2 + 4700000 * Ad + 4700 * Real.log K₁ + 10000 * |Lb| +
      40 * 4700 * 9400 + 94000 * Real.log Sξ with hβ'
    have hQle : ∀ n : ℕ, 1 ≤ n → Q n ≤ α * (n * Real.log n) + β' * n := by
      intro n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      set Ln := Real.log n with hLn
      have hLn0 : 0 ≤ Ln := Real.log_nonneg hn'
      have hnL : 0 ≤ (n : ℝ) * Ln := mul_nonneg hn0.le hLn0
      have hNr : ((Nn n : ℕ) : ℝ) = 4700 * n := by unfold Nn; push_cast; ring
      have hlN : Real.log ((Nn n : ℕ) : ℝ) = Real.log 4700 + Ln := by
        rw [hNr, Real.log_mul (by norm_num) hn0.ne']
      have hlM : Real.log (Mr n) = Real.log 1000 + Ln := by
        unfold Mr; rw [Real.log_mul (by norm_num) hn0.ne']
      have hl2N : Real.log (2 * ((Nn n : ℕ) : ℝ)) = Real.log 9400 + Ln := by
        rw [hNr, show (2 : ℝ) * (4700 * n) = 9400 * n by ring, Real.log_mul (by norm_num) hn0.ne']
      have b4700 : Real.log 4700 ≤ 4700 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4700 by norm_num); linarith
      have b1000 : Real.log 1000 ≤ 1000 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 by norm_num); linarith
      have b9400 : Real.log 9400 ≤ 9400 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9400 by norm_num); linarith
      have l4700 : 0 ≤ Real.log 4700 := Real.log_nonneg (by norm_num)
      have hKN : Kn n ≤ Nn n := by unfold Kn Nn; omega
      have hNK : Nn n - Kn n = 10 := by unfold Kn Nn; omega
      have hNlogN : ((Nn n : ℕ) : ℝ) * Real.log ((Nn n : ℕ) : ℝ) ≤ 4700 * 4700 * n + 4700 * (n * Ln) := by
        rw [hlN, hNr]; nlinarith [mul_le_mul_of_nonneg_left b4700 hn0.le]
      have hlogN0 : 0 ≤ Real.log ((Nn n : ℕ) : ℝ) := by rw [hlN]; linarith
      have t1 : Real.log ((Kn n).factorial) ≤ 4700 * 4700 * n + 4700 * (n * Ln) := by
        refine le_trans ?_ hNlogN
        calc Real.log ((Kn n).factorial) ≤ Real.log ((Nn n).factorial) := by
              apply Real.log_le_log (by positivity); exact_mod_cast Nat.factorial_le hKN
          _ ≤ _ := log_factorial_le _
      have t2 : ((Nn n : ℕ) : ℝ) * (Ad * Real.log (Mr n)) ≤
          4700 * 1000 * Ad * n + 4700 * Ad * (n * Ln) := by
        rw [hNr, hlM]
        nlinarith [mul_le_mul_of_nonneg_left b1000 (by positivity : 0 ≤ 4700 * (n : ℝ) * Ad)]
      have t4 : 20 * ((Mr n * |Lb| + 4 * ((Nn n : ℕ) : ℝ) * Real.log (2 * ((Nn n : ℕ) : ℝ))) / 2) ≤
          10000 * |Lb| * n + 40 * 4700 * 9400 * n + 40 * 4700 * (n * Ln) := by
        rw [hl2N, hNr]; unfold Mr
        nlinarith [mul_le_mul_of_nonneg_left b9400 (by positivity : 0 ≤ 40 * 4700 * (n : ℝ))]
      have t5 : 2 * Real.log (TF n) ≤
          84 * (4700 * 4700 * n + 4700 * (n * Ln)) + 20 * 4700 * Real.log Sξ * n := by
        have hNpos : (0 : ℝ) < ((Nn n : ℕ) : ℝ) := by rw [hNr]; positivity
        have hD : (0 : ℝ) < ((Nn n : ℕ) : ℝ) ^ 4 * Sξ := by positivity
        have hTFe : Real.log (TF n) = (Kn n) * Real.log ((Nn n : ℕ) : ℝ) +
            (Kn n) * Real.log ((Nn n : ℕ) : ℝ) +
            ((10 * Nn n : ℕ) : ℝ) * (4 * Real.log ((Nn n : ℕ) : ℝ) + Real.log Sξ) := by
          rw [hTF]; dsimp only; unfold transferFactor
          rw [hNK, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow, Real.log_pow,
            Real.log_mul (by positivity) (by linarith : (0 : ℝ) < Sξ).ne', Real.log_pow]
          push_cast; ring
        have hKr : ((Kn n : ℕ) : ℝ) ≤ ((Nn n : ℕ) : ℝ) := by exact_mod_cast hKN
        have hk1 : ((Kn n : ℕ) : ℝ) * Real.log ((Nn n : ℕ) : ℝ) ≤
            ((Nn n : ℕ) : ℝ) * Real.log ((Nn n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hKr hlogN0
        have hlS : 0 ≤ Real.log Sξ := Real.log_nonneg hSξ1
        rw [hTFe]
        push_cast
        rw [hNr] at hk1 ⊢
        rw [hNr] at hNlogN
        nlinarith
      have hlK : 0 ≤ Real.log K₁ := Real.log_nonneg hK₁
      rw [hQ]; dsimp only
      rw [show ((Nn n : ℕ) : ℝ) * Real.log K₁ = 4700 * Real.log K₁ * n by rw [hNr]; ring]
      rw [hα, hβ']
      nlinarith [t1, t2, t4, t5, abs_nonneg Lb]
    have hQ0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ Q n := by
      intro n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hNr : ((Nn n : ℕ) : ℝ) = 4700 * n := by unfold Nn; push_cast; ring
      have hN1 : (1 : ℝ) ≤ ((Nn n : ℕ) : ℝ) := by rw [hNr]; linarith
      have hTF1 : 1 ≤ TF n := by
        rw [hTF]; dsimp only; unfold transferFactor
        have hD : (1 : ℝ) ≤ ((Nn n : ℕ) : ℝ) ^ 4 * Sξ := by
          have := one_le_pow₀ (n := 4) hN1; nlinarith
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ hN1) (one_le_pow₀ hN1)) (one_le_pow₀ hD)
      have a1 : 0 ≤ Real.log ((Kn n).factorial) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      have a2 : 0 ≤ Real.log (Mr n) := Real.log_nonneg (one_le_Mr' n hn)
      have a3 : 0 ≤ Real.log K₁ := Real.log_nonneg hK₁
      have a4 : 0 ≤ Real.log (2 * ((Nn n : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
      have a5 : 0 ≤ Real.log (TF n) := Real.log_nonneg hTF1
      have a6 : 0 ≤ Mr n := by unfold Mr; positivity
      rw [hQ]; dsimp only
      have : 0 ≤ ((Nn n : ℕ) : ℝ) * (Ad * Real.log (Mr n)) := by positivity
      have : 0 ≤ ((Nn n : ℕ) : ℝ) * Real.log K₁ := by positivity
      have : 0 ≤ Mr n * |Lb| := by positivity
      have : 0 ≤ 4 * ((Nn n : ℕ) : ℝ) * Real.log (2 * ((Nn n : ℕ) : ℝ)) := by positivity
      linarith
    have hW : Tendsto (fun n : ℕ => α * (Real.log n / n) + β' * (1 / (n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_log_div_nat.const_mul α).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul β')
      simpa using this
    have hQt : Tendsto (fun n : ℕ => Q n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (hQ0 n hn) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_iff₀ (by positivity)]
        have := hQle n hn
        have e : (α * (Real.log n / n) + β' * (1 / (n : ℝ))) * (n : ℝ) ^ 2 =
            α * (n * Real.log n) + β' * n := by field_simp
        rw [e]; exact this
    have := h1.add hQt
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    exact (eq_aux (Mr n) n rfl hn0 _ _ (Q n)).symm
  · -- the bound for each `n`
    intro n hn rows cols
    have hb := minor_bound ξ w V Lb hw0 hw1 hlb Ad K₁ hAd0 hK₁ hrow n hn rows cols
    refine hb.trans ?_
    have hM1 := one_le_Mr' n hn
    have hMpos : 0 < Mr n := by linarith
    have hNr : ((Nn n : ℕ) : ℝ) = 4700 * n := by unfold Nn; push_cast; ring
    have hN1 : 1 ≤ Nn n := by unfold Nn; omega
    have hTFpos : 0 < TF n := by
      rw [hTF]; dsimp only
      have : (0 : ℝ) < ((Nn n : ℕ) : ℝ) := by rw [hNr]; positivity
      have hS : (0 : ℝ) < Sξ := by linarith
      exact transferFactor_pos _ _ _ _ this (mul_pos (pow_pos this 4) hS) hN1
    have hKf : (0 : ℝ) < (Kn n).factorial := by positivity
    have hsum : (∑ j ∈ Finset.range (Nn n), (Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
          2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n) + Real.log K₁)) ≤
        Mr n * ∑ j ∈ Finset.range (Nn n), g (j / Mr n) +
          ((Nn n : ℕ) : ℝ) * (Ad * Real.log (Mr n)) + ((Nn n : ℕ) : ℝ) * Real.log K₁ := by
      rw [Finset.mul_sum]
      have : ∀ j ∈ Finset.range (Nn n), Mr n * V (j / Mr n) + 4 * j * Real.log (Mr n) -
          2 * Real.log ((2 * j).factorial) + Ad * Real.log (Mr n) + Real.log K₁ ≤
          Mr n * g (j / Mr n) + (Ad * Real.log (Mr n) + Real.log K₁) := by
        intro j _
        have := row_term_le (Mr n) (V (j / Mr n)) hMpos j
        rw [hg]; dsimp only
        linarith
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    change (Kn n).factorial * Real.exp _ * TF n ^ 2 ≤ _
    rw [← Real.exp_log hKf, ← Real.exp_log (pow_pos hTFpos 2), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, hE, hQ]
    dsimp only
    have hsq : (1000 * (n : ℝ)) ^ 2 = Mr n ^ 2 := by unfold Mr; ring
    rw [hsq]
    push_cast
    linarith

end Beta38.Analytic
