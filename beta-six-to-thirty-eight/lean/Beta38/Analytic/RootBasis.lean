module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/RootBasis.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.RootBasisAlg

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial MeasureTheory Set

theorem rb_Mr_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Mr n := by
  unfold Mr; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem one_le_Mr {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Mr n := by
  unfold Mr; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem rb_norm_zPt_le {y : ℝ} (hy : 0 ≤ y) : ‖zPt y‖ ≤ 1 + 7 * y := by
  unfold zPt eta
  have h1 : ‖((6 : ℝ) : ℂ) + Complex.I‖ ≤ 7 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
  nlinarith

theorem gam_sq {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    gam n y ^ 2 = (Mr n : ℂ) ^ 2 * (zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 := by
  have hM : (Mr n : ℂ) ≠ 0 := by exact_mod_cast (rb_Mr_pos hn).ne'
  unfold gam
  field_simp

theorem norm_Zsub_le {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ‖(zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - zPt y ^ 2‖ ≤ (‖zPt y‖ + 1) / Mr n := by
  have hM := rb_Mr_pos hn
  have hM1 := one_le_Mr hn
  have hMc : (Mr n : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - zPt y ^ 2 =
      zPt y * ((1 / Mr n : ℝ) : ℂ) + ((1 / (4 * Mr n ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h1 : 1 / (4 * Mr n ^ 2) ≤ 1 / Mr n := by
    rw [div_le_div_iff₀ (by positivity) hM]; nlinarith
  calc ‖zPt y‖ * (1 / Mr n) + 1 / (4 * Mr n ^ 2) ≤ ‖zPt y‖ * (1 / Mr n) + 1 / Mr n := by linarith
    _ = (‖zPt y‖ + 1) / Mr n := by ring

theorem near_root {u a M : ℝ} {Zy Z ρ : ℂ} (hu0 : 0 ≤ u) (hu : ‖Zy‖ = u ^ 2) (hρ : ‖ρ‖ ≤ a)
    (hM : 0 < M) (hZ : ‖Z - Zy‖ ≤ (u + 1) / M) :
    ‖Z - ρ‖ ≤ max ‖Zy - ρ‖ delta * Real.exp (50 * (a + 3) / M) := by
  set D := max ‖Zy - ρ‖ delta with hD
  have hδ : delta = 1 / 50 := rfl
  have hD1 : delta ≤ D := le_max_right _ _
  have hD2 : ‖Zy - ρ‖ ≤ D := le_max_left _ _
  have ha : 0 ≤ a := (norm_nonneg _).trans hρ
  have hD0 : 0 ≤ D := by rw [hδ] at hD1; linarith
  have hlow : u ^ 2 - a ≤ ‖Zy - ρ‖ := by
    have := norm_sub_norm_le Zy ρ
    rw [hu] at this; linarith
  have key : u + 1 ≤ 50 * (a + 3) * D := by
    by_cases h : u + 1 ≤ u ^ 2 - a
    · have : D ≤ 50 * (a + 3) * D := by nlinarith
      linarith
    · have hu2 : u ≤ a + 2 := by nlinarith
      rw [hδ] at hD1
      nlinarith
  calc ‖Z - ρ‖ = ‖(Z - Zy) + (Zy - ρ)‖ := by ring_nf
    _ ≤ ‖Z - Zy‖ + ‖Zy - ρ‖ := norm_add_le _ _
    _ ≤ (50 * (a + 3) * D) / M + D := by
        gcongr
        exact hZ.trans (div_le_div_of_nonneg_right key hM.le)
    _ = D * (50 * (a + 3) / M + 1) := by ring
    _ ≤ D * Real.exp (50 * (a + 3) / M) := by
        gcongr; exact Real.add_one_le_exp _

section RootMeasure

variable {ι : Type} [Fintype ι]

theorem aeval_quadF (x a : ℂ) : aeval x (quadF a) = (x - a) * (x - (starRingEnd ℂ) a) := by
  rw [aeval_def, eval₂_eq_eval_map, map_quadF]
  simp

theorem norm_aeval_Et (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) (x : ℂ) :
    ‖aeval x (Et ξ w n j)‖ = (1 / ((2 * j).factorial : ℝ)) *
      ‖x - (Mr n : ℂ) ^ 2‖ ^ fillDeg w n j *
      ∏ l, (‖x - (Mr n : ℂ) ^ 2 * ξ l‖ *
        ‖x - (Mr n : ℂ) ^ 2 * (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l := by
  simp only [Et, map_mul, map_pow, map_prod, aeval_C, aeval_X, map_sub, aeval_quadF, norm_mul,
    norm_pow, norm_prod, map_mul, map_pow, Complex.conj_ofReal]
  congr 2
  rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_sq_mul_sub (M : ℝ) (Z ρ : ℂ) :
    ‖(M : ℂ) ^ 2 * Z - (M : ℂ) ^ 2 * ρ‖ = M ^ 2 * ‖Z - ρ‖ := by
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_aeval_Et_mul (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l)
    (hw1 : ∀ s, ∑ l, w s l = 1) (n j : ℕ) (Z : ℂ) :
    ‖aeval ((Mr n : ℂ) ^ 2 * Z) (Et ξ w n j)‖ = (1 / ((2 * j).factorial : ℝ)) * Mr n ^ (2 * j) *
      (‖Z - 1‖ ^ fillDeg w n j *
      ∏ l, (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l) := by
  rw [norm_aeval_Et]
  have h1 : ‖(Mr n : ℂ) ^ 2 * Z - (Mr n : ℂ) ^ 2‖ = Mr n ^ 2 * ‖Z - 1‖ := by
    rw [← norm_sq_mul_sub, mul_one]
  rw [h1]
  have h3 : ∀ l ∈ Finset.univ, (‖(Mr n : ℂ) ^ 2 * Z - (Mr n : ℂ) ^ 2 * ξ l‖ *
      ‖(Mr n : ℂ) ^ 2 * Z - (Mr n : ℂ) ^ 2 * (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l =
      (Mr n ^ 4) ^ mult w n j l *
        (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l := by
    intro l _; rw [norm_sq_mul_sub, norm_sq_mul_sub, ← mul_pow]; ring
  rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hj := fillDeg_add w hw hw1 n j
  have e : Mr n ^ (2 * j) = (Mr n ^ 2) ^ fillDeg w n j * (Mr n ^ 4) ^ (∑ l, mult w n j l) := by
    have : 2 * j = 2 * fillDeg w n j + 4 * ∑ l, mult w n j l := by omega
    rw [this, pow_add, pow_mul, pow_mul]
  rw [e]
  ring

theorem norm_aeval_Et_gam (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l)
    (hw1 : ∀ s, ∑ l, w s l = 1) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (y : ℝ) :
    ‖aeval (gam n y ^ 2) (Et ξ w n j)‖ = (1 / ((2 * j).factorial : ℝ)) * Mr n ^ (2 * j) *
      (‖(zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - 1‖ ^ fillDeg w n j *
      ∏ l, (‖(zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - ξ l‖ *
        ‖(zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l) := by
  rw [gam_sq hn, norm_aeval_Et_mul ξ w hw hw1]

theorem sum_mult_K_le (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l) (n j : ℕ) (Zy : ℂ) :
    ∑ l, (mult w n j l : ℝ) * (Real.log (max ‖Zy - ξ l‖ delta) +
        Real.log (max ‖Zy - (starRingEnd ℂ) (ξ l)‖ delta)) ≤
      (j / 2) * potential ξ (w (j / Mr n)) Zy + (Fintype.card ι : ℝ) * (2 * Real.log 50) := by
  have hlog : ∀ t : ℝ, -Real.log 50 ≤ Real.log (max t delta) := by
    intro t
    have : Real.log delta = -Real.log 50 := by
      rw [show delta = (50 : ℝ)⁻¹ by norm_num [delta], Real.log_inv]
    rw [← this]
    exact Real.log_le_log (by norm_num [delta]) (le_max_right _ _)
  have hL : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
  unfold potential
  rw [Finset.mul_sum]
  have hc : (Fintype.card ι : ℝ) * (2 * Real.log 50) = ∑ _l : ι, 2 * Real.log 50 := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  set K := Real.log (max ‖Zy - ξ l‖ delta) + Real.log (max ‖Zy - (starRingEnd ℂ) (ξ l)‖ delta)
  have hK : -(2 * Real.log 50) ≤ K := by
    have := hlog ‖Zy - ξ l‖; have := hlog ‖Zy - (starRingEnd ℂ) (ξ l)‖; simp only [K]; linarith
  have hm1 := mult_le w hw n j l
  have hm2 := lt_mult_add_one w n j l
  rcases le_or_gt 0 K with h | h
  · have := mul_le_mul_of_nonneg_right hm1 h
    have e : (j : ℝ) / 2 * (w ((j : ℝ) / Mr n) l * K) = (j : ℝ) * w ((j : ℝ) / Mr n) l / 2 * K := by
      ring
    rw [e]; linarith
  · have h3 := mul_le_mul (show (j : ℝ) * w ((j : ℝ) / Mr n) l / 2 - mult w n j l ≤ 1 by linarith)
      (show -K ≤ 2 * Real.log 50 by linarith) (by linarith) zero_le_one
    have e : (j : ℝ) / 2 * (w ((j : ℝ) / Mr n) l * K) = (j : ℝ) * w ((j : ℝ) / Mr n) l / 2 * K := by
      ring
    rw [e]; nlinarith

theorem etBound : EtBoundStmt := by
  intro ι _ ξ w hw hw1
  have hS : 0 ≤ ∑ l, ‖ξ l‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 + ∑ l, ‖ξ l‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 50 * (a + 3) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hk0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log 50 := Real.log_nonneg (by norm_num)
  have hL58 : 0 ≤ Real.log 58 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (Fintype.card ι : ℝ) + 2 * (Fintype.card ι : ℝ) * Real.log 58 +
      5 * c + (Fintype.card ι : ℝ) * (2 * Real.log 50) := ⟨_, rfl⟩
  refine ⟨A, ?_⟩
  intro n hn j hj y hy
  have hM := rb_Mr_pos hn
  have hM1 := one_le_Mr hn
  have hu0 : 0 ≤ ‖zPt y‖ := norm_nonneg _
  have huy := rb_norm_zPt_le hy
  have hZ := norm_Zsub_le hn y
  have hu : ‖zPt y ^ 2‖ = ‖zPt y‖ ^ 2 := norm_pow _ _
  have hroot : ∀ ρ : ℂ, ‖ρ‖ ≤ a → ‖(zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 - ρ‖ ≤
      max ‖zPt y ^ 2 - ρ‖ delta * Real.exp (c / Mr n) := by
    intro ρ hρ; rw [hc]; exact near_root hu0 hu hρ hM hZ
  rw [norm_aeval_Et_gam ξ w hw hw1 hn]
  generalize (zPt y + 1 / (2 * (Mr n : ℂ))) ^ 2 = Z at hroot hZ ⊢
  have hy2 : (1 : ℝ) ≤ 2 + y := by linarith
  have hlogy : 0 ≤ Real.log (2 + y) := Real.log_nonneg hy2
  -- the filler
  have hfill : ‖Z - 1‖ ^ fillDeg w n j ≤
      Real.exp (2 * (Fintype.card ι : ℝ) * (Real.log 58 + 2 * Real.log (2 + y))) := by
    have h1 : ‖Z - 1‖ ≤ ‖zPt y‖ ^ 2 + ‖zPt y‖ + 2 := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub Z (zPt y ^ 2) 1
      have e2 := norm_sub_le (zPt y ^ 2) 1
      have e3 : (‖zPt y‖ + 1) / Mr n ≤ ‖zPt y‖ + 1 := div_le_self (by linarith) hM1
      rw [hu, norm_one] at e2
      linarith
    have hb1 : 1 ≤ ‖zPt y‖ ^ 2 + ‖zPt y‖ + 2 := by nlinarith
    have hb2 : ‖zPt y‖ ^ 2 + ‖zPt y‖ + 2 ≤ 58 * (2 + y) ^ 2 := by nlinarith
    calc ‖Z - 1‖ ^ fillDeg w n j ≤ (‖zPt y‖ ^ 2 + ‖zPt y‖ + 2) ^ fillDeg w n j :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ ≤ (‖zPt y‖ ^ 2 + ‖zPt y‖ + 2) ^ (2 * Fintype.card ι) :=
          pow_le_pow_right₀ hb1 (fillDeg_le w hw1 n j)
      _ ≤ (58 * (2 + y) ^ 2) ^ (2 * Fintype.card ι) := pow_le_pow_left₀ (by linarith) hb2 _
      _ = _ := by
          rw [show 2 * (Fintype.card ι : ℝ) * (Real.log 58 + 2 * Real.log (2 + y)) =
              ((2 * Fintype.card ι : ℕ) : ℝ) * Real.log (58 * (2 + y) ^ 2) by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
  -- the root factors
  have hDpos : ∀ ρ : ℂ, 0 < max ‖zPt y ^ 2 - ρ‖ delta :=
    fun ρ => lt_of_lt_of_le (by norm_num [delta]) (le_max_right _ _)
  have hprod : ∏ l, (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l ≤
      ∏ l, ((max ‖zPt y ^ 2 - ξ l‖ delta * max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta) ^
        mult w n j l * (Real.exp (c / Mr n) ^ 2) ^ mult w n j l) := by
    refine Finset.prod_le_prod₀ (fun l _ => by positivity) (fun l _ => ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hξ : ‖ξ l‖ ≤ a := by have := norm_le_of_mem_sum (ξ := ξ) l; linarith
    have hξ' : ‖(starRingEnd ℂ) (ξ l)‖ ≤ a := by rwa [Complex.norm_conj]
    calc ‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖ ≤
        (max ‖zPt y ^ 2 - ξ l‖ delta * Real.exp (c / Mr n)) *
          (max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta * Real.exp (c / Mr n)) :=
          mul_le_mul (hroot _ hξ) (hroot _ hξ') (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hexp : ∏ l, (max ‖zPt y ^ 2 - ξ l‖ delta * max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta) ^
        mult w n j l = Real.exp (∑ l, (mult w n j l : ℝ) * (Real.log (max ‖zPt y ^ 2 - ξ l‖ delta) +
          Real.log (max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (hDpos _), Real.exp_log (hDpos _)]
  have hE : (Real.exp (c / Mr n) ^ 2) ^ (∑ l, mult w n j l) ≤ Real.exp (5 * c) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : ((2 * ∑ l, mult w n j l : ℕ) : ℝ) ≤ j := by exact_mod_cast two_sum_mult_le w hw hw1 n j
    have h2 : (j : ℝ) ≤ 5 * Mr n := by
      have : j ≤ 4700 * n := by unfold Nn at hj; omega
      have : (j : ℝ) ≤ 4700 * n := by exact_mod_cast this
      unfold Mr; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h3 : 0 ≤ c / Mr n := by positivity
    calc ((2 * ∑ l, mult w n j l : ℕ) : ℝ) * (c / Mr n) ≤ (5 * Mr n) * (c / Mr n) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) h3
      _ = 5 * c := by field_simp
  have hK := sum_mult_K_le ξ w hw n j (zPt y ^ 2)
  have hP : ‖Z - 1‖ ^ fillDeg w n j *
      ∏ l, (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l ≤
      Real.exp ((j / 2) * potential ξ (w (j / Mr n)) (zPt y ^ 2) + A * Real.log (2 + y) + A) := by
    have hQ : ∏ l, (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l ≤
        Real.exp (∑ l, (mult w n j l : ℝ) * (Real.log (max ‖zPt y ^ 2 - ξ l‖ delta) +
          Real.log (max ‖zPt y ^ 2 - (starRingEnd ℂ) (ξ l)‖ delta))) * Real.exp (5 * c) := by
      refine hprod.trans ?_
      rw [hexp]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    refine (mul_le_mul hfill hQ (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 : 0 ≤ (A - 4 * (Fintype.card ι : ℝ)) * Real.log (2 + y) := by
      refine mul_nonneg ?_ hlogy
      rw [hA]; ring_nf; positivity
    rw [hA] at h4 ⊢
    nlinarith
  have hF : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc 1 / ((2 * j).factorial : ℝ) * Mr n ^ (2 * j) *
        (‖Z - 1‖ ^ fillDeg w n j * ∏ l, (‖Z - ξ l‖ * ‖Z - (starRingEnd ℂ) (ξ l)‖) ^ mult w n j l)
      ≤ 1 / ((2 * j).factorial : ℝ) * Mr n ^ (2 * j) *
        Real.exp ((j / 2) * potential ξ (w (j / Mr n)) (zPt y ^ 2) + A * Real.log (2 + y) + A) := by
        gcongr
    _ = _ := by
        rw [show 2 * (j : ℝ) * Real.log (Mr n) - Real.log ((2 * j).factorial) +
            (j / 2) * potential ξ (w (j / Mr n)) (zPt y ^ 2) + A * Real.log (2 + y) + A =
            ((2 * j : ℕ) : ℝ) * Real.log (Mr n) - Real.log ((2 * j).factorial) +
            ((j / 2) * potential ξ (w (j / Mr n)) (zPt y ^ 2) + A * Real.log (2 + y) + A) by
              push_cast; ring]
        conv_rhs => rw [Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hM,
          Real.exp_log hF]
        field_simp

end RootMeasure

theorem integral_log_upper (y : ℝ) :
    (∫ x in (-1 : ℝ)..1, Real.log ‖zPt y + x‖) ≤ 2 * Real.log (‖zPt y‖ + 1) := by
  have hL : 0 ≤ Real.log (‖zPt y‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg (zPt y)])
  by_cases hI : IntervalIntegrable (fun x : ℝ => Real.log ‖zPt y + x‖) volume (-1) 1
  · have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hI
      (intervalIntegrable_const (c := Real.log (‖zPt y‖ + 1))) (fun x hx => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    · rcases (norm_nonneg (zPt y + x)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; exact hL
      · refine Real.log_le_log h0 ?_
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
        linarith
  · rw [intervalIntegral.integral_undef hI]
    linarith

theorem re_zPt_add (y x : ℝ) : (zPt y + (x : ℂ)).re = 1 + 6 * y + x := by
  simp [zPt, eta]

theorem integral_log_lower {y α : ℝ} (hy : 0 ≤ y) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    2 * α * Real.log (1 - α) ≤ ∫ x in (-α)..α, Real.log ‖zPt y + x‖ := by
  have hlow : ∀ x ∈ Set.Icc (-α) α, 1 - α ≤ ‖zPt y + (x : ℂ)‖ := by
    intro x hx
    have := Complex.re_le_norm (zPt y + (x : ℂ))
    rw [re_zPt_add] at this
    linarith [hx.1]
  have hcont : ContinuousOn (fun x : ℝ => Real.log ‖zPt y + x‖) (Set.uIcc (-α) α) := by
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have := hlow x hx
    linarith
  have h := intervalIntegral.integral_mono_on (by linarith : -α ≤ α)
    (intervalIntegrable_const (μ := volume) (c := Real.log (1 - α))) hcont.intervalIntegrable
    (fun x hx => Real.log_le_log (by linarith) (hlow x hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem alpha_nonneg (i : Fin 34) : 0 ≤ alpha i := by unfold alpha; positivity

theorem rb_alpha_lt_one (i : Fin 34) : alpha i < 1 := by
  have h : profileA i < 1000 := by revert i; decide
  unfold alpha
  rw [div_lt_one (by norm_num)]
  exact_mod_cast h

theorem Gfun_le {y : ℝ} (hy : 0 ≤ y) :
    Gfun y ≤ Sconst + 10 * Real.log (‖zPt y‖ + 1) -
      ∑ i, 2 * alpha i * Real.log (1 - alpha i) := by
  unfold Gfun
  have h1 := integral_log_upper y
  have h2 : ∑ i, 2 * alpha i * Real.log (1 - alpha i) ≤
      ∑ i, ∫ x in (-alpha i)..(alpha i), Real.log ‖zPt y + x‖ :=
    Finset.sum_le_sum fun i _ => integral_log_lower hy (alpha_nonneg i) (rb_alpha_lt_one i)
  linarith

theorem potential_le {ι : Type} [Fintype ι] (ξ : ι → ℂ) (w : ι → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hw1 : ∑ l, w l = 1) (Z : ℂ) :
    potential ξ w Z ≤ 2 * Real.log (‖Z‖ + ∑ l, ‖ξ l‖ + 1) := by
  have hS : ∀ l, ‖ξ l‖ ≤ ∑ l, ‖ξ l‖ := fun l => norm_le_of_mem_sum l
  have hb : ∀ ρ : ℂ, ‖ρ‖ ≤ ∑ l, ‖ξ l‖ →
      Real.log (max ‖Z - ρ‖ delta) ≤ Real.log (‖Z‖ + ∑ l, ‖ξ l‖ + 1) := by
    intro ρ hρ
    refine Real.log_le_log (lt_of_lt_of_le (by norm_num [delta]) (le_max_right _ _)) ?_
    refine max_le ?_ ?_
    · have := norm_sub_le Z ρ; linarith
    · have := norm_nonneg Z; have := norm_nonneg ρ; norm_num [delta]; linarith
  unfold potential
  calc ∑ l, w l * (Real.log (max ‖Z - ξ l‖ delta) + Real.log (max ‖Z - (starRingEnd ℂ) (ξ l)‖ delta))
      ≤ ∑ l, w l * (2 * Real.log (‖Z‖ + ∑ l, ‖ξ l‖ + 1)) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hw l)
        have := hb _ (hS l)
        have := hb ((starRingEnd ℂ) (ξ l)) (by rw [Complex.norm_conj]; exact hS l)
        linarith
    _ = 2 * Real.log (‖Z‖ + ∑ l, ‖ξ l‖ + 1) := by rw [← Finset.sum_mul, hw1, one_mul]

theorem lhsGrowth : LhsGrowthStmt := by
  intro ι _ ξ w hw hw1
  have hS : 0 ≤ ∑ l, ‖ξ l‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  obtain ⟨Ka, hKa⟩ : ∃ K : ℝ, K = ∑ i, 2 * alpha i * Real.log (1 - alpha i) := ⟨_, rfl⟩
  have hCc : (0 : ℝ) < Cc := by norm_num [Cc]
  have hl7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hla : 0 ≤ Real.log (∑ l, ‖ξ l‖ + 50) := Real.log_nonneg (by linarith)
  refine ⟨|Sconst| + 10 * Real.log 7 + |Ka| + 2 * Cc * Real.log (∑ l, ‖ξ l‖ + 50) + 10 + 4 * Cc,
    fun s hs y hy => ?_⟩
  have hy2 : (1 : ℝ) ≤ 2 + y := by linarith
  have hlogy : 0 ≤ Real.log (2 + y) := Real.log_nonneg hy2
  have hu0 : 0 ≤ ‖zPt y‖ := norm_nonneg _
  have huy := rb_norm_zPt_le hy
  -- the weight exponent
  have hG := Gfun_le hy
  rw [← hKa] at hG
  have hlu : Real.log (‖zPt y‖ + 1) ≤ Real.log 7 + Real.log (2 + y) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  -- the potential
  have hP := potential_le ξ (w s) (hw s) (hw1 s) (zPt y ^ 2)
  have hlp : Real.log (‖zPt y ^ 2‖ + ∑ l, ‖ξ l‖ + 1) ≤
      Real.log (∑ l, ‖ξ l‖ + 50) + 2 * Real.log (2 + y) := by
    have e : 2 * Real.log (2 + y) = Real.log ((2 + y) ^ 2) := by rw [Real.log_pow]; norm_num
    rw [e, ← Real.log_mul (by linarith) (by positivity), norm_pow]
    refine Real.log_le_log (by positivity) ?_
    have h1 : ‖zPt y‖ ^ 2 ≤ 49 * (2 + y) ^ 2 := by nlinarith
    have h2 : (∑ l, ‖ξ l‖ + 1) ≤ (∑ l, ‖ξ l‖ + 1) * (2 + y) ^ 2 := by
      have : (1 : ℝ) ≤ (2 + y) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hlp0 : 0 ≤ Real.log (‖zPt y ^ 2‖ + ∑ l, ‖ξ l‖ + 1) :=
    Real.log_nonneg (by linarith [norm_nonneg (zPt y ^ 2)])
  have hsP : s * potential ξ (w s) (zPt y ^ 2) ≤
      Cc * (2 * (Real.log (∑ l, ‖ξ l‖ + 50) + 2 * Real.log (2 + y))) := by
    calc s * potential ξ (w s) (zPt y ^ 2)
        ≤ s * (2 * Real.log (‖zPt y ^ 2‖ + ∑ l, ‖ξ l‖ + 1)) := mul_le_mul_of_nonneg_left hP hs.1
      _ ≤ Cc * (2 * Real.log (‖zPt y ^ 2‖ + ∑ l, ‖ξ l‖ + 1)) :=
          mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _ ≤ _ := by gcongr
  have hc1 : Sconst ≤ |Sconst| := le_abs_self _
  have hc2 : -Ka ≤ |Ka| := neg_le_abs _
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ |Sconst| + 10 * Real.log 7 + |Ka| +
    2 * Cc * Real.log (∑ l, ‖ξ l‖ + 50)) hlogy]

end Beta38.Analytic.CO
