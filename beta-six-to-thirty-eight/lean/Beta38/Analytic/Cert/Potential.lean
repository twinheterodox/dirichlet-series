module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Potential.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Integrals

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real Complex
open Beta38.Analytic

def cpt (c : ℚ × ℚ) : ℂ := ⟨c.1, c.2⟩

def Kxi (ξ : ℂ) (y : ℝ) : ℝ :=
  Real.log (max ‖zPt y ^ 2 - ξ‖ delta) + Real.log (max ‖zPt y ^ 2 - (starRingEnd ℂ) ξ‖ delta)

lemma zsq_re (y : ℝ) : (zPt y ^ 2).re = (1 + 6 * y) ^ 2 - y ^ 2 := by
  rw [sq, Complex.mul_re, zPt_re, zPt_im]; ring

lemma zsq_im (y : ℝ) : (zPt y ^ 2).im = 2 * (1 + 6 * y) * y := by
  rw [sq, Complex.mul_im, zPt_re, zPt_im]; ring

lemma norm_sq_sub (y : ℝ) (p q : ℝ) :
    ‖zPt y ^ 2 - (⟨p, q⟩ : ℂ)‖ ^ 2 = ((1 + 6 * y) ^ 2 - y ^ 2 - p) ^ 2 + (2 * (1 + 6 * y) * y - q) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, zsq_re, zsq_im]; ring

lemma norm_le_l1 (y : ℝ) (p q : ℝ) :
    ‖zPt y ^ 2 - (⟨p, q⟩ : ℂ)‖ ≤ |(1 + 6 * y) ^ 2 - y ^ 2 - p| + |2 * (1 + 6 * y) * y - q| := by
  have := Complex.norm_le_abs_re_add_abs_im (zPt y ^ 2 - (⟨p, q⟩ : ℂ))
  rwa [Complex.sub_re, Complex.sub_im, zsq_re, zsq_im] at this

lemma conj_mk (p q : ℝ) : (starRingEnd ℂ) (⟨p, q⟩ : ℂ) = ⟨p, -q⟩ := by
  apply Complex.ext <;> simp

theorem chord_bound (ξ : ℂ) {y0 y y1 : ℝ} (h0 : y0 ≤ y) (h1 : y ≤ y1) :
    ‖zPt y ^ 2 - ξ‖ ≤ max ‖zPt y0 ^ 2 - ξ‖ ‖zPt y1 ^ 2 - ξ‖ + 37 * (y1 - y0) ^ 2 / 4 := by
  rcases (h0.trans h1).eq_or_lt with hh | hh
  · have : y = y0 := le_antisymm (hh ▸ h1) h0
    subst this
    have := le_max_left ‖zPt y ^ 2 - ξ‖ ‖zPt y1 ^ 2 - ξ‖
    nlinarith [sq_nonneg (y1 - y)]
  set h := y1 - y0 with hhdef
  have hpos : 0 < h := by linarith
  set W : ℂ := (eta : ℂ) + Complex.I
  have hz : ∀ t : ℝ, zPt t = 1 + W * (t : ℂ) := fun t => rfl
  have hid : (h : ℂ) * (zPt y ^ 2 - ξ) = ((y1 - y : ℝ) : ℂ) * (zPt y0 ^ 2 - ξ) +
      ((y - y0 : ℝ) : ℂ) * (zPt y1 ^ 2 - ξ) + (h : ℂ) * (W ^ 2 * (((y - y0) * (y - y1) : ℝ) : ℂ)) := by
    rw [hz, hz, hz, hhdef]; push_cast; ring
  have hW : ‖W ^ 2‖ = 37 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    simp [W, eta]; norm_num
  have hab : 0 ≤ (y - y0) * (y1 - y) := mul_nonneg (by linarith) (by linarith)
  have hq : |(y - y0) * (y - y1)| ≤ h ^ 2 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y - y0 - (y1 - y))]
  set m := max ‖zPt y0 ^ 2 - ξ‖ ‖zPt y1 ^ 2 - ξ‖
  have hn := congrArg norm hid
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hn
  have htri := norm_add₃_le (a := ((y1 - y : ℝ) : ℂ) * (zPt y0 ^ 2 - ξ))
    (b := ((y - y0 : ℝ) : ℂ) * (zPt y1 ^ 2 - ξ)) (c := (h : ℂ) * (W ^ 2 * (((y - y0) * (y - y1) : ℝ) : ℂ)))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ y1 - y), abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - y0),
    abs_of_pos hpos, hW] at htri
  have hm0 : ‖zPt y0 ^ 2 - ξ‖ ≤ m := le_max_left _ _
  have hm1 : ‖zPt y1 ^ 2 - ξ‖ ≤ m := le_max_right _ _
  have key : h * ‖zPt y ^ 2 - ξ‖ ≤ h * (m + 37 * h ^ 2 / 4) := by
    rw [hn]
    refine htri.trans ?_
    have e1 : (y1 - y) * ‖zPt y0 ^ 2 - ξ‖ ≤ (y1 - y) * m := mul_le_mul_of_nonneg_left hm0 (by linarith)
    have e2 : (y - y0) * ‖zPt y1 ^ 2 - ξ‖ ≤ (y - y0) * m := mul_le_mul_of_nonneg_left hm1 (by linarith)
    have e3 : h * (37 * |(y - y0) * (y - y1)|) ≤ h * (37 * (h ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    nlinarith
  have := le_of_mul_le_mul_left key hpos
  linarith

lemma max_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]

theorem log_cell_bound {d d0 d1 e D0 D1 l0 l1 L0 L1 : ℝ} (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (he : 0 ≤ e)
    (hd : d ≤ max d0 d1 + e) (hD0 : d0 ^ 2 = D0) (hD1 : d1 ^ 2 = D1) (hl0 : d0 ≤ l0) (hl1 : d1 ≤ l1)
    (hL0 : Real.log (max D0 (1 / 2500)) ≤ L0) (hL1 : Real.log (max D1 (1 / 2500)) ≤ L1) :
    Real.log (max d (1 / 50)) ≤
      max L0 L1 / 2 + (2 * e * max (max l0 l1) (1 / 50) + e * e) / max (max D0 D1) (1 / 2500) / 2 := by
  set m := max (max d0 d1) (1 / 50)
  set M := max (max D0 D1) (1 / 2500)
  set l := max (max l0 l1) (1 / 50)
  have hm : (1 / 50 : ℝ) ≤ m := le_max_right _ _
  have hm0 : 0 ≤ max d0 d1 := le_max_of_le_left hd0
  have hmM : m ^ 2 = M := by
    simp only [m, M]
    rw [max_sq_eq hm0 (by norm_num), max_sq_eq hd0 hd1, hD0, hD1]; norm_num
  have hml : m ≤ l := max_le_max (max_le_max hl0 hl1) le_rfl
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hmax : max d0 d1 ≤ m := le_max_left _ _
  have h1 : max d (1 / 50) ≤ m + e := max_le (by linarith) (by linarith)
  have h2 : Real.log (max d (1 / 50)) ≤ Real.log (m + e) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) h1
  have hme : 0 < m + e := by linarith
  have h3 : Real.log (m + e) = Real.log ((m + e) ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
  have h4 : (m + e) ^ 2 ≤ M + (2 * e * l + e * e) := by nlinarith
  have h5 : Real.log ((m + e) ^ 2) ≤ Real.log (M + (2 * e * l + e * e)) :=
    Real.log_le_log (by positivity) h4
  have ht : 0 ≤ 2 * e * l + e * e := by have : 0 ≤ l := (by linarith); positivity
  have h6 : Real.log (M + (2 * e * l + e * e)) ≤ Real.log M + (2 * e * l + e * e) / M := by
    have := Real.log_le_sub_one_of_pos (show 0 < (M + (2 * e * l + e * e)) / M by positivity)
    rw [Real.log_div (by positivity) hMpos.ne'] at this
    have e7 : (M + (2 * e * l + e * e)) / M - 1 = (2 * e * l + e * e) / M := by field_simp; ring
    linarith
  have h7 : Real.log M ≤ max L0 L1 := by
    have hM : M = max (max D0 (1 / 2500)) (max D1 (1 / 2500)) := by
      simp only [M]; rw [max_max_max_comm, max_self]
    rcases le_total (max D0 (1 / 2500)) (max D1 (1 / 2500)) with h | h
    · rw [hM, max_eq_right h]; exact hL1.trans (le_max_right _ _)
    · rw [hM, max_eq_left h]; exact hL0.trans (le_max_left _ _)
  linarith

end Beta38.Analytic.CE
