module

public import EvenBetaCounts.GridDecay

@[expose] public section

namespace EvenBetaCounts

open Filter Real
open scoped Topology

/-- A summable majorant times a geometric bound suffices after clearing LCM denominators. -/
theorem tendsto_cleared_tsum_of_geometric {S : ℕ} {R : ℝ} {F : ℕ → ℕ → ℝ}
    {g : ℕ → ℝ} (hR : 0 < R) (hrate : R * exp 1 ^ S < 1)
    (hg : Summable g) (hg₀ : ∀ k, 0 ≤ g k)
    (hF : ∀ᶠ n in atTop, ∀ k, |F n k| ≤ R ^ n * g k) :
    Tendsto (fun n ↦ (((4 * Nat.lcmUpto n : ℕ) : ℝ)^S) * ∑' k, F n k) oddAtTop (𝓝 0) := by
  let δ (n : ℕ) : ℝ := ((4 * Nat.lcmUpto n : ℕ) : ℝ)^S
  let C : ℝ := ∑' k, g k
  have hC : 0 ≤ C := tsum_nonneg hg₀
  have hd (n : ℕ) : 0 ≤ δ n := by dsimp [δ]; positivity
  obtain ⟨q, hRq, hq⟩ := exists_between hrate
  have hq₀ : 0 ≤ q := le_of_lt ((by positivity : 0 < R * exp 1 ^ S).trans hRq)
  have ht : Tendsto (fun n ↦ R * δ n ^ ((n : ℝ)⁻¹)) atTop (𝓝 (R * exp 1 ^ S)) :=
    (tendsto_delta_root S).const_mul R
  have hδ := ht.eventually_le_const hRq
  have hbound : ∀ᶠ n in atTop, |δ n * ∑' k, F n k| ≤ q^n * C := by
    filter_upwards [hF, hδ, eventually_ne_atTop (0 : ℕ)] with n hn hs hn₀
    have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ R * δ n ^ ((n : ℝ)⁻¹)) hs n
    rw [mul_pow, Real.rpow_inv_natCast_pow (hd n) hn₀] at hs'
    have hsum : |∑' k, F n k| ≤ R^n * C := by
      have hmaj : Summable (fun k ↦ R^n * g k) := hg.mul_left _
      have hsumm : Summable (fun k ↦ ‖F n k‖) := hmaj.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa only [Real.norm_eq_abs] using hn k)
      rw [← hg.tsum_mul_left (R^n), ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsumm).trans
        (hsumm.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hn k) hmaj)
    rw [abs_mul, abs_of_nonneg (hd n)]
    refine (mul_le_mul_of_nonneg_left hsum (hd n)).trans ?_
    rw [← mul_assoc, mul_comm (δ n)]
    exact mul_le_mul_of_nonneg_right hs' hC
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hqT := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const C
  simp only [zero_mul] at hqT
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (hbound.filter_mono inf_le_left)
    (tendsto_inf_left hqT)

noncomputable def gridForm (B r S b : ℕ) (W : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (W n ((4*(k : ℝ)+1)/b) * baseReal B r S n ((4*(k : ℝ)+1)/b) -
    W n ((4*(k : ℝ)+3)/b) * baseReal B r S n ((4*(k : ℝ)+3)/b))

/-- Decay of the cleared form for any multiplier with the prescribed degree bound. -/
theorem tendsto_cleared_gridForm {B r S b E : ℕ} {u C : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hb : 0 < b) (hbB : b ≤ B)
    (hdeg : (2*r+4)*totientSum B < S) (hE : E+3 ≤ S) (hu : 0 < u) (hC : 0 < C)
    (hf : saddleTest B r S u < 1) (hU : rateTest B r S u < 1)
    (W : ℕ → ℝ → ℝ) (hw : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → (n : ℝ) ≤ y → |W n y| ≤ C*y^E) :
    Tendsto (fun n ↦ (((4 * Nat.lcmUpto n : ℕ) : ℝ)^S) * gridForm B r S b W n)
      oddAtTop (𝓝 0) := by
  obtain ⟨R,hR,hR',h⟩ := eventual_weighted_grid_bound hB hr hb hbB hdeg hE hu hC hf hU W hw
  let g (k : ℕ) := (2 * (b : ℝ)^2) * (1 / ((k : ℝ)+1)^2)
  have hs : Summable g := by
    let f (k : ℕ) : ℝ := 1 / (k : ℝ)^2
    have hf' : Summable f := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    have hshift := (summable_nat_add_iff (f := f) 1).mpr hf'
    exact (hshift.mul_left (2 * (b : ℝ)^2)).congr (fun k ↦ by simp [f, g])
  unfold gridForm
  apply tendsto_cleared_tsum_of_geometric hR hR' hs (fun _ ↦ by dsimp [g]; positivity)
  filter_upwards [h] with n hn
  intro k
  let f (j : ℝ) := W n (j/b) * baseReal B r S n (j/b)
  have hterm (i : ℕ) (hi : 0 < i) :
      |f (4 * (k : ℝ) + i)| ≤ R^n * ((b : ℝ)^2 / ((k : ℝ)+1)^2) := by
    have hh := hn (4*k+i) (by omega)
    push_cast at hh
    refine hh.trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le _)
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  change |f (4*(k : ℝ)+1) - f (4*(k : ℝ)+3)| ≤ R^n * g k
  have h1 := hterm 1 (by decide)
  have h3 := hterm 3 (by decide)
  push_cast at h1 h3
  refine (abs_sub _ _).trans ((add_le_add h1 h3).trans ?_)
  dsimp only [g]
  ring_nf
  exact le_rfl

end EvenBetaCounts
