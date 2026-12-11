module

public import EvenBetaCounts.UniformDecay
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace EvenBetaCounts

open Real Filter Polynomial
open scoped Topology

private theorem log_one_add_nat_div_tendsto :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ)+1) / (n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h' := h.mul ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1)
  simp only [add_zero, zero_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : 0 < (n : ℝ)+1 := by positivity
  change log ((n : ℝ)+1) / ((n : ℝ)+1) * (1 + 1/(n : ℝ)) = _
  field_simp

private theorem eventual_poly_lt_geometric {c d a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * a + c * log ((n : ℝ) + 1) + d ≤ (n : ℝ) * b := by
  have h := (log_one_add_nat_div_tendsto.const_mul c).add (tendsto_const_div_atTop_nhds_zero_nat d)
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const (sub_pos.mpr hab), eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have he : c * (log ((n : ℝ)+1) / n) + d / n = (c*log ((n : ℝ)+1)+d)/n := by ring
  rw [he] at hn
  have := (div_lt_iff₀ hn').mp hn
  linarith only [this]

private theorem grid_zero_initial {B r S n b j : ℕ} (hb : 0 < b) (hbB : b ≤ B)
    (hj : j ≤ r*n*b) : baseReal B r S n ((j : ℝ)/b) = 0 := by
  let k := r*n*b-j
  have hk : k ≤ (2*r+4)*n*b := by dsimp [k]; nlinarith [Nat.sub_le (r*n*b) j]
  have h := numerator_eval_grid hb hbB hk
  have he : ((r*n : ℕ) : ℚ) - (k : ℚ)/b = (j : ℚ)/b := by
    dsimp only [k]
    rw [Nat.cast_sub hj]
    push_cast
    field_simp
    ring
  rw [he] at h
  have hh' : eval₂ (Rat.castHom ℝ) ((j : ℝ)/b) (numerator B r n) = 0 := by
    have hf : (Rat.castHom ℝ) ((j : ℚ)/b) = (j : ℝ)/b := by rw [map_div₀, map_natCast, map_natCast]
    rw [← hf, eval₂_at_apply, h, map_zero]
  simp only [baseReal, hh', mul_zero, zero_div]

/-- A global geometric majorant. Retaining the first denominator factor
leaves an inverse square on the grid after multiplication by a polynomial
of fixed degree. -/
theorem eventual_weighted_grid_bound {B r S b E : ℕ} {u C : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hb : 0 < b) (hbB : b ≤ B)
    (hdeg : (2*r+4)*totientSum B < S) (hE : E+3 ≤ S) (hu : 0 < u) (hC : 0 < C)
    (hf : saddleTest B r S u < 1) (hU : rateTest B r S u < 1)
    (W : ℕ → ℝ → ℝ) (hw : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → (n : ℝ) ≤ y → |W n y| ≤ C*y^E) :
    ∃ R : ℝ, 0 < R ∧ R * exp 1 ^ S < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, 0 < j → |W n ((j : ℝ)/b) * baseReal B r S n ((j : ℝ)/b)| ≤
        R ^ n * ((b : ℝ)^2 / (j : ℝ)^2) := by
  obtain ⟨G,hG,hGG,hprof⟩ := exp_profile_mul_exp_lt_one hB hr hdeg hu hf hU
  have hpS : 0 < exp 1 ^ S := pow_pos (exp_pos _) _
  obtain ⟨R,hGR,hR⟩ := exists_between ((lt_div_iff₀ hpS).mpr hGG)
  have hRp := hG.trans hGR
  have hR' : R * exp 1 ^ S < 1 := (lt_div_iff₀ hpS).mp hR
  refine ⟨R,hRp,hR',?_⟩
  let D := totientSum B
  let L := 2*r+4
  let M : ℝ := 1 + (B : ℝ)*L
  let c : ℝ := (S : ℝ) + ((S : ℝ) - (D : ℝ)*L) + D
  let d : ℝ := ((S : ℝ) - (D : ℝ)*L) + (D : ℝ)*log M + log C
  have hlogGR := log_lt_log hG hGR
  filter_upwards [eventual_poly_lt_geometric (c := c) (d := d) hlogGR, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  intro j hj
  let y : ℝ := (j : ℝ)/b
  have hbp : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hjp : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hyp : 0 < y := div_pos hjp hbp
  have hfactor : (b : ℝ)^2 / (j : ℝ)^2 = (y^2)⁻¹ := by dsimp only [y]; rw [div_pow, inv_div]
  rw [hfactor]
  by_cases hj₀ : j ≤ r*n*b
  · rw [grid_zero_initial hb hbB hj₀, mul_zero, abs_zero]
    positivity
  have hj₁ : r*n*b+1 ≤ j := by omega
  let t := y - (r*n : ℕ)
  have hh : (r*n : ℕ) + (1 : ℝ)/b ≤ y := by
    apply (le_div_iff₀ hbp).mpr
    have H : (((r*n*b+1 : ℕ) : ℝ)) ≤ j := Nat.cast_le.mpr hj₁
    push_cast at H
    rw [add_mul, div_mul_cancel₀ _ hbp.ne']
    simpa only [Nat.cast_mul] using H
  have ht : 1/(B:ℝ) ≤ t := by
    have h := one_div_le_one_div_of_le hbp (show (b : ℝ) ≤ B from Nat.cast_le.mpr hbB)
    dsimp only [t]
    linarith only [hh,h]
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have ht₀ : 0 < t := (one_div_pos.mpr hBp).trans_le ht
  have hy_eq : t + (r*n : ℕ) = y := sub_add_cancel ..
  have hyn : (n : ℝ) ≤ y := by
    have H : (n : ℝ) ≤ ((r*n : ℕ) : ℝ) := Nat.cast_le.mpr (by
      simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ r from hr))
    linarith only [hh,H,one_div_pos.mpr hbp]
  have hy1 : 1 ≤ y := (show (1 : ℝ) ≤ n by exact_mod_cast hn₀).trans hyn
  have htn : t ≤ y := sub_le_self _ (Nat.cast_nonneg _)
  have h := baseReal_log_bound hB hn₀ hdeg.le ht₀
  dsimp only at h
  rw [hy_eq] at h
  obtain ⟨hbase, hbound⟩ := h
  have h₁ : profile (normalizer B L) D r S (t/(n : ℝ)) ≤ log G :=
    (le_log_iff_exp_le hG).mpr (hprof _ (div_pos ht₀ hn'))
  have h₂ : log (t+((L*n : ℕ) : ℝ))-log t ≤ log M + log (n : ℝ) := by
    have H : (t+((L*n : ℕ) : ℝ))/t ≤ M*(n : ℝ) := by
      apply (div_le_iff₀ ht₀).mpr
      have hBt : 1 ≤ (B : ℝ)*t := by
        have H := (div_le_iff₀ hBp).mp ht
        rwa [mul_comm] at H
      have H := mul_le_mul_of_nonneg_right hBt (show 0 ≤ (L : ℝ)*n by positivity)
      have H' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn₀) ht₀.le
      dsimp only [M]
      push_cast
      nlinarith only [H,H']
    have H := log_le_log (by positivity : 0 < (t+((L*n : ℕ) : ℝ))/t) H
    rw [log_div (by positivity) ht₀.ne', log_mul (by dsimp [M]; positivity) hn'.ne'] at H
    exact H
  have h₃ := log_le_log ht₀ htn
  have h₄ := log_le_log hn' (show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
  have hDL : 0 ≤ (S : ℝ) - (D : ℝ)*L := by
    apply sub_nonneg.mpr
    exact_mod_cast (show D*L ≤ S by rw [Nat.mul_comm]; exact hdeg.le)
  have h₅ : ((E : ℝ)+3) ≤ S := by exact_mod_cast hE
  have hly : 0 ≤ log y := log_nonneg hy1
  have hlog : log (baseReal B r S n y) + log C + ((E : ℝ)+2)*log y ≤ (n : ℝ)*log R := by
    have h1 := mul_le_mul_of_nonneg_left h₁ hn'.le
    have h2 := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) D)
    have h4 := mul_le_mul_of_nonneg_left h₄ (add_nonneg hDL (Nat.cast_nonneg (α := ℝ) D))
    have h5 := mul_le_mul_of_nonneg_right h₅ hly
    dsimp only [c,d] at hn
    change log (baseReal B r S n y) ≤ (n : ℝ)*profile (normalizer B L) D r S (t/(n:ℝ)) +
      (S : ℝ)*log ((n : ℝ)+1) + ((S : ℝ) - (D : ℝ)*L)*(log n+1) +
      (D : ℝ)*(log (t+(L*n : ℕ))-log t) + log t - (S : ℝ)*log y at hbound
    linarith only [hbound,h1,h2,h₃,h4,h5,hn]
  have hV : 0 < C * y^E * baseReal B r S n y * y^2 := by positivity
  have hV' : C*y^E*baseReal B r S n y * y^2 ≤ R^n := by
    apply (log_le_log_iff hV (pow_pos hRp _)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hbase.ne',
      log_mul hC.ne' (by positivity), log_pow, log_pow, log_pow]
    norm_num
    linarith only [hlog]
  change |W n y * baseReal B r S n y| ≤ R^n * (y^2)⁻¹
  rw [abs_mul, abs_of_pos hbase]
  apply (mul_le_mul_of_nonneg_right (hw n y hy1 hyn) hbase.le).trans
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hyp _)).mpr hV'

end EvenBetaCounts
