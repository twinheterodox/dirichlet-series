module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/CertMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CertInterface
public import Beta38.Analytic.Cert.Grid.All
public import Beta38.Analytic.Cert.Hat

@[expose] public section

noncomputable section

namespace Beta38.Analytic

open Real Set Finset BetaIrr.Interval BetaIrr.Interval.IV Beta38.Analytic.CE

namespace CE

lemma rows_sum_nat : ∀ j < 25, ∑ l : Fin 20, (rowsD.getD j []).getD l 0 = 100000000 := by decide +kernel

lemma rows_len : ∀ j < 25, (rowsD.getD j []).length = 20 := by decide +kernel

lemma cen_len : cenD.length = 20 := by decide +kernel

lemma sc_eq_q : ∀ j < 25, scD.getD j 0 = (j : ℚ) * (47 / 10) / 24 / 100000000 := by decide +kernel

set_option synthInstance.maxSize 2048 in
lemma knots_mem : ∀ j < 25, (scD.getD j 0, rowsD.getD j [], htsD.getD j 0) ∈ cfgD.knots := by
  decide +kernel

def Ttail : ℚ := cfgD.Shi + 10 / 25 + 2 * (17979 / 1000) / 24 + 2 * (47 / 10) * 3 / 625 - piLo * 4 - 4

lemma tail_le_hts : ∀ j < 25, Ttail ≤ htsD.getD j 0 := by decide +kernel

lemma cen_small : ∀ l < 20, |(cenD.getD l (0, 0)).1| + |(cenD.getD l (0, 0)).2| ≤ 3 := by decide +kernel

def trapQ : ℚ := ∑ j ∈ range 25, htsD.getD j 0 * (if j = 0 ∨ j = 24 then 1 / 2 else 1)

def Lq : ℚ := 224 / 100

lemma log2C_lo : (logF (47 / 5)).loGe Lq = true := by decide +kernel

lemma expo_q : (47 / 10 : ℚ) / 24 * trapQ - 2 * (47 / 10) ^ 2 * Lq + 3 * (47 / 10) ^ 2 ≤ -220 := by
  decide +kernel

def xiF (l : Fin 20) : ℂ := cpt (cenD.getD l (0, 0))
def nF (j : ℕ) (l : Fin 20) : ℝ := (((rowsD.getD j []).getD l 0 : ℕ) : ℝ)
def scF (j : ℕ) : ℝ := ((scD.getD j 0 : ℚ) : ℝ)
def hF (j : ℕ) : ℝ := ((htsD.getD j 0 : ℚ) : ℝ)
def hj (s : ℝ) (j : ℕ) : ℝ := hat (((24 : ℕ) : ℝ) / Cc * s - j)
def Vf (s : ℝ) : ℝ := ∑ j ∈ range 25, hF j * hj s j
def wF (s : ℝ) (l : Fin 20) : ℝ :=
  if 0 < s ∧ s ≤ Cc then (∑ j ∈ range 25, hj s j * scF j * nF j l) / s else nF 1 l / 100000000

lemma Cc_pos : (0 : ℝ) < Cc := by norm_num [Cc]

lemma t_range {s : ℝ} (hs : s ∈ Icc 0 Cc) :
    0 ≤ ((24 : ℕ) : ℝ) / Cc * s ∧ ((24 : ℕ) : ℝ) / Cc * s ≤ ((24 : ℕ) : ℝ) := by
  have := Cc_pos
  refine ⟨by have := hs.1; positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ this]
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

lemma hj_partition {s : ℝ} (hs : s ∈ Icc 0 Cc) : ∑ j ∈ range 25, hj s j = 1 :=
  hat_partition 24 (by norm_num) (t_range hs).1 (t_range hs).2

lemma hj_moment {s : ℝ} (hs : s ∈ Icc 0 Cc) : ∑ j ∈ range 25, hj s j * j = ((24 : ℕ) : ℝ) / Cc * s :=
  hat_first_moment 24 (by norm_num) (t_range hs).1 (t_range hs).2

lemma hj_nonneg (s : ℝ) (j : ℕ) : 0 ≤ hj s j := hat_nonneg _

lemma nF_nonneg (j : ℕ) (l : Fin 20) : 0 ≤ nF j l := Nat.cast_nonneg _

lemma rows_sum {j : ℕ} (h : j < 25) : ∑ l : Fin 20, nF j l = 100000000 := by
  unfold nF; exact_mod_cast rows_sum_nat j h

lemma scF_eq {j : ℕ} (h : j < 25) : scF j = j * Cc / 24 / 100000000 := by
  unfold scF; rw [sc_eq_q j h]; push_cast; norm_num [Cc]

lemma scF_nonneg {j : ℕ} (h : j < 25) : 0 ≤ scF j := by rw [scF_eq h]; have := Cc_pos; positivity

lemma wF_nonneg (s : ℝ) (l : Fin 20) : 0 ≤ wF s l := by
  unfold wF
  split_ifs with h
  · apply div_nonneg _ h.1.le
    apply Finset.sum_nonneg; intro j hj'
    exact mul_nonneg (mul_nonneg (hj_nonneg _ _) (scF_nonneg (mem_range.1 hj'))) (nF_nonneg _ _)
  · exact div_nonneg (nF_nonneg _ _) (by norm_num)

lemma wF_sum (s : ℝ) : ∑ l, wF s l = 1 := by
  unfold wF
  split_ifs with h
  · rw [← Finset.sum_div, Finset.sum_comm]
    have hs : s ∈ Icc 0 Cc := ⟨h.1.le, h.2⟩
    have e : ∑ j ∈ range 25, ∑ l : Fin 20, hj s j * scF j * nF j l =
        ∑ j ∈ range 25, hj s j * j * (Cc / 24) := by
      apply Finset.sum_congr rfl; intro j hjr
      rw [← Finset.mul_sum, rows_sum (mem_range.1 hjr), scF_eq (mem_range.1 hjr)]; ring
    rw [e, ← Finset.sum_mul, hj_moment hs]
    have := Cc_pos
    have hs0 : s ≠ 0 := h.1.ne'
    field_simp
    push_cast; ring
  · rw [← Finset.sum_div, rows_sum (by norm_num)]; norm_num

lemma Vf_continuous : Continuous Vf := by
  unfold Vf hj
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hat_continuous.comp (by fun_prop))

lemma Vf_ge {s : ℝ} (hs : s ∈ Icc 0 Cc) : ((Ttail : ℚ) : ℝ) ≤ Vf s := by
  unfold Vf
  calc ((Ttail : ℚ) : ℝ) = ∑ j ∈ range 25, ((Ttail : ℚ) : ℝ) * hj s j := by
        rw [← Finset.mul_sum, hj_partition hs, mul_one]
    _ ≤ ∑ j ∈ range 25, hF j * hj s j := by
        apply Finset.sum_le_sum; intro j hjr
        apply mul_le_mul_of_nonneg_right _ (hj_nonneg _ _)
        unfold hF; exact_mod_cast tail_le_hts j (mem_range.1 hjr)

lemma potL_range (y : ℝ) : ∀ (r : List ℕ) (c : List (ℚ × ℚ)),
    potL r c y = ∑ l ∈ range (min r.length c.length), ((r.getD l 0 : ℕ) : ℝ) * Kxi (cpt (c.getD l (0, 0))) y
  | [], c => by simp [potL]
  | n :: ns, [] => by simp [potL]
  | n :: ns, d :: ds => by
    rw [potL, potL_range y ns ds]
    simp only [List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    ring

lemma potL_fin {j : ℕ} (h : j < 25) (y : ℝ) :
    potL (rowsD.getD j []) cenD y = ∑ l : Fin 20, nF j l * Kxi (xiF l) y := by
  rw [potL_range, rows_len j h, cen_len, min_self, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma potential_eq (s y : ℝ) : potential xiF (wF s) (zPt y ^ 2) = ∑ l, wF s l * Kxi (xiF l) y := rfl

lemma s_pot {s : ℝ} (hs : s ∈ Icc 0 Cc) (y : ℝ) :
    s * potential xiF (wF s) (zPt y ^ 2) =
      ∑ j ∈ range 25, hj s j * (scF j * potL (rowsD.getD j []) cenD y) := by
  rw [potential_eq]
  rcases hs.1.lt_or_eq with hpos | hzero
  · have hw : ∀ l, wF s l = (∑ j ∈ range 25, hj s j * scF j * nF j l) / s := fun l => by
      unfold wF; rw [ite_eq_left ⟨hpos, hs.2⟩]
    simp_rw [hw]
    rw [Finset.mul_sum]
    have e : ∀ l : Fin 20, s * ((∑ j ∈ range 25, hj s j * scF j * nF j l) / s * Kxi (xiF l) y) =
        ∑ j ∈ range 25, hj s j * scF j * nF j l * Kxi (xiF l) y := fun l => by
      have hs0 : s ≠ 0 := hpos.ne'
      rw [← Finset.sum_mul]; field_simp
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hjr
    rw [potL_fin (mem_range.1 hjr), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _; ring
  · subst hzero
    rw [zero_mul]
    symm
    apply Finset.sum_eq_zero; intro j hjr
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [scF_eq (by norm_num)]; simp
    · have : hj 0 j = 0 := by
        unfold hj; apply hat_zero
        have : (1 : ℝ) ≤ j := by exact_mod_cast h0
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; exact this
      rw [this, zero_mul]

theorem pointwise {s : ℝ} (hs : s ∈ Icc 0 Cc) {y : ℝ} (hy : 0 ≤ y) :
    Gfun y - Real.pi * y + s * potential xiF (wF s) (zPt y ^ 2) ≤ Vf s := by
  rcases le_total y 4 with h4 | h4
  · have hK := gridAll y hy h4
    rw [s_pot hs]
    have hb : Gfun y - Real.pi * y = ∑ j ∈ range 25, hj s j * base y := by
      rw [← Finset.sum_mul, hj_partition hs, one_mul]; rfl
    rw [hb, ← Finset.sum_add_distrib]
    unfold Vf
    apply Finset.sum_le_sum; intro j hjr
    have hk := hK _ (knots_mem j (mem_range.1 hjr))
    simp only at hk
    rw [← mul_add, mul_comm (hF j)]
    exact mul_le_mul_of_nonneg_left hk (hj_nonneg _ _)
  · have hξ : ∀ l, ‖xiF l‖ ≤ 3 := fun l => by
      unfold xiF cpt
      have h1 := Complex.norm_le_abs_re_add_abs_im (⟨((cenD.getD l (0, 0)).1 : ℝ), ((cenD.getD l (0, 0)).2 : ℝ)⟩ : ℂ)
      have h2 : ((|(cenD.getD l (0, 0)).1| + |(cenD.getD l (0, 0)).2| : ℚ) : ℝ) ≤ ((3 : ℚ) : ℝ) := by
        exact_mod_cast cen_small l l.2
      push_cast at h2
      simp only at h1
      linarith
    have ht := tail_bound xiF (wF s) 3 (by norm_num) hξ (wF_nonneg s) (wF_sum s) hs.1 hs.2 h4
    have hS := Sconst_le
    have hpi : ((piLo : ℚ) : ℝ) ≤ Real.pi := by
      have := Real.pi_gt_d20; simp only [piLo]; push_cast; norm_num at this ⊢; linarith
    have hT : Sconst + 10 / 25 + 2 * (17979 / 1000) / 24 + 2 * Cc * 3 / 625 - Real.pi * 4 - 4 ≤
        ((Ttail : ℚ) : ℝ) := by
      unfold Ttail; push_cast; norm_num [Cc] at hS ⊢; linarith
    linarith [Vf_ge hs]

lemma integral_Vf : ∫ s in (0 : ℝ)..Cc, Vf s = ((((47 / 10 : ℚ) / 24 * trapQ : ℚ)) : ℝ) := by
  unfold Vf
  have hint : ∀ j ∈ range 25, IntervalIntegrable (fun s => hF j * hj s j) MeasureTheory.volume 0 Cc :=
    fun j _ => Continuous.intervalIntegrable
      (by unfold hj; exact continuous_const.mul (hat_continuous.comp (by fun_prop))) _ _
  rw [intervalIntegral.integral_finsetSum hint]
  have e : ∀ j ∈ range 25, ∫ s in (0 : ℝ)..Cc, hF j * hj s j =
      hF j * (Cc / 24 * (if j = 0 ∨ j = 24 then 1 / 2 else 1)) := by
    intro j hjr
    rw [intervalIntegral.integral_const_mul]
    unfold hj
    rw [hat_integral_scaled 24 (by norm_num) Cc_pos j (by have := mem_range.1 hjr; omega)]
    norm_num
  rw [Finset.sum_congr rfl e]
  unfold trapQ hF
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> norm_num [Cc] <;> ring

theorem exponent_Vf : exponent Vf ≤ Asplit := by
  unfold exponent Asplit
  rw [integral_Vf]
  have hL : ((Lq : ℚ) : ℝ) ≤ Real.log (2 * Cc) := by
    have := ge_of_loGe (mem_logF (47 / 5)) log2C_lo
    have e : (((47 / 5 : ℚ)) : ℝ) = 2 * Cc := by norm_num [Cc]
    rwa [e] at this
  have hq : (((47 / 10 : ℚ) / 24 * trapQ - 2 * (47 / 10) ^ 2 * Lq + 3 * (47 / 10) ^ 2 : ℚ) : ℝ) ≤
      ((-220 : ℚ) : ℝ) := by exact_mod_cast expo_q
  push_cast at hq
  have hC2 : (0 : ℝ) ≤ 2 * Cc ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hL hC2
  norm_num [Cc] at this hq ⊢
  linarith

end CE

theorem analyticCert : AnalyticCertProp :=
  ⟨Fin 20, inferInstance, CE.xiF, CE.wF, CE.Vf, ((CE.Ttail : ℚ) : ℝ),
    fun s l => CE.wF_nonneg s l, CE.wF_sum, CE.Vf_continuous.continuousOn,
    fun _ hs => CE.Vf_ge hs, fun _ hs _ hy => CE.pointwise hs hy, CE.exponent_Vf⟩

end Beta38.Analytic
