module

public import EvenBeta.AbelDerivatives
public import EvenBeta.TailContinuation
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-! Normalized derivative bounds for both half-integer tails. Their
Taylor coefficients come from absolutely convergent series at the
endpoint, and the binomial bound supplies the exponential cost. -/

namespace EvenBeta

open Set
open scoped Topology

noncomputable def tailWeight (M t : ℕ) : ℝ := (M : ℝ) + t + 1 / 2

private theorem tailWeight_pos (M t : ℕ) : 0 < tailWeight M t := by
  unfold tailWeight
  positivity

private theorem one_le_tailWeight {M : ℕ} (hM : 0 < M) (t : ℕ) : 1 ≤ tailWeight M t := by
  unfold tailWeight
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith [Nat.cast_nonneg (α := ℝ) t]

private theorem norm_iteratedDeriv_inverse_pow (t j : ℕ) (z : ℝ) (hz : 1 ≤ |z|) :
    ‖iteratedDeriv j (fun y : ℝ ↦ y⁻¹ ^ (t + 1)) z‖ ≤
      (j.factorial : ℝ) * ((t + j).choose j : ℝ) := by
  have he : (fun y : ℝ ↦ y⁻¹ ^ (t + 1)) = fun y : ℝ ↦ y ^ (-((t + 1 : ℕ) : ℤ)) := by
    funext y
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [he, iteratedDeriv_eq_iterate, iter_deriv_zpow, Real.norm_eq_abs, abs_mul,
    Finset.abs_prod, abs_zpow]
  have hp (l : ℕ) : |((-((t + 1 : ℕ) : ℤ) : ℤ) : ℝ) - l| = ((t + 1 + l : ℕ) : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) l])]
    ring
  simp only [hp]
  rw [← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  apply mul_le_of_le_one_right (by positivity)
  have hzpos : 0 < |z| := by linarith
  rw [show (-((t + 1 : ℕ) : ℤ) - j : ℤ) = -((t + 1 + j : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

private theorem norm_iteratedDeriv_nat_pow (t j : ℕ) (z : ℝ) (hz : |z| ≤ 1) :
    ‖iteratedDeriv j (fun y : ℝ ↦ y ^ t) z‖ ≤ (j.factorial : ℝ) * (t.choose j : ℝ) := by
  rw [iteratedDeriv_pow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hz)

private theorem tailWeight_majorant {M m k : ℕ} (hM : 0 < M) (h : k + 2 ≤ m) (t : ℕ) :
    ((M : ℝ) / tailWeight M t) ^ (m - k) ≤ (M : ℝ) ^ 2 * (((t : ℝ) + 1) ^ 2)⁻¹ := by
  have hx := tailWeight_pos M t
  have h₁ : (M : ℝ) / tailWeight M t ≤ 1 := by
    apply (div_le_one₀ hx).2
    unfold tailWeight
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have h₂ : (t : ℝ) + 1 ≤ tailWeight M t := by
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    unfold tailWeight
    linarith
  calc
    _ ≤ ((M : ℝ) / tailWeight M t) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) h₁ (by omega)
    _ ≤ ((M : ℝ) / ((t : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂) _
    _ = _ := by rw [div_pow, div_eq_mul_inv]

/-- The fixed p-series sum used in the bounds for normalized derivatives. -/
noncomputable def tailPSeriesSum : ℝ := ∑' t : ℕ, (((t : ℝ) + 1) ^ 2)⁻¹

theorem summable_tailPSeries : Summable (fun t : ℕ ↦ (((t : ℝ) + 1) ^ 2)⁻¹) := by
  have he := summable_pow_div_add (1 : ℝ) 2 1 (by decide : 1 < 2)
  apply he.congr
  intro t
  simp only [Nat.cast_one, one_div, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem tailPSeriesSum_nonneg : 0 ≤ tailPSeriesSum := tsum_nonneg fun _ ↦ by positivity

private theorem tail_choose_bound (M t k : ℕ) (hM : 0 < M) (hk : 2 * M ≤ k)
    (v : ℕ) (hv : v = t + k ∨ v = 2 * M + t) :
    (v.choose k : ℝ) ≤ Real.exp (k : ℝ) * (tailWeight M t / M) ^ k := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hu : (v : ℝ) * M ≤ (k : ℝ) * tailWeight M t := by
    have hMk : (2 : ℝ) * M ≤ k := by exact_mod_cast hk
    have ht : (0 : ℝ) ≤ t := by positivity
    rcases hv with rfl | rfl <;> push_cast <;> unfold tailWeight <;> nlinarith [
      mul_nonneg (show (k : ℝ) - M ≥ 0 by linarith) ht,
      mul_nonneg (show (k : ℝ) - 2 * M ≥ 0 by linarith) hMp.le]
  have hu' : (v : ℝ) / k ≤ tailWeight M t / M := (div_le_div_iff₀ hkp hMp).2 (by simpa only [mul_comm] using hu)
  calc
    _ ≤ (Real.exp 1 / (k : ℝ) * v) ^ k := choose_le_exp_pow v k (by omega)
    _ = Real.exp (k : ℝ) * ((v : ℝ) / k) ^ k := by
      rw [show Real.exp 1 / (k : ℝ) * v = Real.exp 1 * ((v : ℝ) / k) by ring,
        mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by gcongr

end EvenBeta

namespace EvenBeta

open Set
open scoped Topology

private noncomputable def tailTerm (positive : Bool) (M : ℕ) (A : ℕ → ℝ) (t : ℕ) (z : ℝ) :=
  A t * if positive then z⁻¹ ^ (t + 1) else z ^ (2 * M + t)

private noncomputable def tailInterval (positive : Bool) : Set ℝ :=
  if positive then Ioo (-2) (-1) else Ioo (-1) (-(1 / 2))

private theorem isOpen_tailInterval (positive : Bool) : IsOpen (tailInterval positive) := by
  cases positive <;> exact isOpen_Ioo

private theorem endpoint_mem_closure_tailInterval (positive : Bool) :
    (-1 : ℝ) ∈ closure (tailInterval positive) := by
  cases positive <;> norm_num [tailInterval, closure_Ioo]

private theorem neg_of_mem_closure_tailInterval {positive : Bool} {z : ℝ}
    (hz : z ∈ closure (tailInterval positive)) : z < 0 := by
  cases positive <;> simp [tailInterval, closure_Ioo] at hz <;> linarith [hz.2]

private theorem norm_tailTerm_derivative_le (positive : Bool)
    (M : ℕ) (A : ℕ → ℝ) (t j : ℕ) {z : ℝ}
    (hz : z ∈ closure (tailInterval positive)) :
    ‖iteratedDeriv j (tailTerm positive M A t) z‖ ≤
      |A t| * ((j.factorial : ℝ) * (((if positive then t + j else 2 * M + t).choose j : ℕ) : ℝ)) := by
  cases positive
  · have hz' : |z| ≤ 1 := by
      rw [abs_of_neg (neg_of_mem_closure_tailInterval hz)]
      simp [tailInterval, closure_Ioo] at hz
      linarith [hz.1]
    change ‖iteratedDeriv j (fun u : ℝ ↦ A t * u ^ (2 * M + t)) z‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs (A t)]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_nat_pow _ _ _ hz') (abs_nonneg _)
  · have hz' : 1 ≤ |z| := by
      rw [abs_of_neg (neg_of_mem_closure_tailInterval hz)]
      simp [tailInterval, closure_Ioo] at hz
      linarith [hz.2]
    change ‖iteratedDeriv j (fun u : ℝ ↦ A t * u⁻¹ ^ (t + 1)) z‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs (A t)]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_inverse_pow _ _ _ hz') (abs_nonneg _)

private theorem cancel_tailWeight {M t k m : ℕ} (hk : k ≤ m) :
    ((M : ℝ) / tailWeight M t) ^ m * (tailWeight M t) ^ k =
      (M : ℝ) ^ k * ((M : ℝ) / tailWeight M t) ^ (m - k) := by
  have hx := tailWeight_pos M t
  have he : ((M : ℝ) / tailWeight M t) ^ m = ((M : ℝ) / tailWeight M t) ^ k *
        ((M : ℝ) / tailWeight M t) ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [he, mul_right_comm, ← mul_pow, div_mul_cancel₀ _ hx.ne']

private theorem normalized_tail_bound
    (positive : Bool) {M k m : ℕ} (hM : 0 < M) (hk : 2 * M ≤ k) (hm : k + 2 ≤ m)
    (A : ℕ → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hA : ∀ t, |A t| ≤ U * ((M : ℝ) / tailWeight M t) ^ m)
    (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g (closure (tailInterval positive)))
    (he : EqOn g (fun z ↦ ∑' t, tailTerm positive M A t z) (tailInterval positive)) :
    |PowerSeries.coeff k (analyticTaylor (-1) g)| ≤
      U * Real.exp (k : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum := by
  let f := tailTerm positive M A
  have hf (i : ℕ) : AnalyticOnNhd ℝ (f i) (closure (tailInterval positive)) := by
    intro z hz
    cases positive
    · exact analyticAt_const.mul (analyticAt_id.pow _)
    · have hz' := neg_of_mem_closure_tailInterval hz
      exact analyticAt_const.mul ((analyticAt_id.inv hz'.ne).pow _)
  have hu (j : ℕ) (hj : j ≤ k) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ i z, z ∈ closure (tailInterval positive) → ‖iteratedDeriv j (f i) z‖ ≤ u i := by
    let C : ℝ := (2 * M + k + 1 : ℕ)
    let V : ℝ := U * (j.factorial : ℝ) * C ^ k * (M : ℝ) ^ k
    have hV : 0 ≤ V := by dsimp [V]; positivity
    refine ⟨fun i ↦ (V * (M : ℝ) ^ 2) * (((i : ℝ) + 1) ^ 2)⁻¹,
      summable_tailPSeries.mul_left _, ?_⟩
    intro i z hz
    have hx := tailWeight_pos M i
    let b := if positive then i + j else 2 * M + i
    have hC : 1 ≤ C := by dsimp [C]; exact_mod_cast (by omega : 1 ≤ 2 * M + k + 1)
    have hB : (b : ℝ) ≤ C * tailWeight M i := by
      have hi : (0 : ℝ) ≤ i := by positivity
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have he' : (b : ℝ) ≤ C + i := by
        have heN : b ≤ (2 * M + k + 1) + i := by
          dsimp [b]
          split <;> omega
        dsimp [C]
        exact_mod_cast heN
      apply he'.trans
      unfold tailWeight
      nlinarith [mul_nonneg (show 0 ≤ C - 1 by linarith) hi,
        mul_nonneg (show 0 ≤ (M : ℝ) - 1 by linarith) (by linarith : 0 ≤ C)]
    have hchoose : (b.choose j : ℝ) ≤ (C * tailWeight M i) ^ k := by
      calc
        _ ≤ (b : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow b j
        _ ≤ (C * tailWeight M i) ^ j := pow_le_pow_left₀ (by positivity) hB _
        _ ≤ _ := pow_le_pow_right₀
          (one_le_mul_of_one_le_of_one_le hC (one_le_tailWeight hM i)) hj
    calc
      _ ≤ |A i| * ((j.factorial : ℝ) * (b.choose j : ℝ)) := norm_tailTerm_derivative_le positive M A i j hz
      _ ≤ U * ((M : ℝ) / tailWeight M i) ^ m * ((j.factorial : ℝ) * (C * tailWeight M i) ^ k) := by
        exact mul_le_mul (hA i) (mul_le_mul_of_nonneg_left hchoose (by positivity))
          (by positivity) (by positivity)
      _ = V * ((M : ℝ) / tailWeight M i) ^ (m - k) := by
        dsimp [V]
        rw [mul_pow]
        linear_combination (U * (j.factorial : ℝ) * C ^ k) *
          cancel_tailWeight (M := M) (t := i) (show k ≤ m by omega)
      _ ≤ _ := by
        change V * _ ≤ (V * (M : ℝ) ^ 2) * _
        rw [mul_assoc V]
        exact mul_le_mul_of_nonneg_left (tailWeight_majorant hM hm i) hV
  have hxe := endpoint_mem_closure_tailInterval positive
  rw [normalized_iteratedDeriv_eq_tsum_at_closure (isOpen_tailInterval positive) k hg hf he hu hxe]
  let B : ℝ := U * Real.exp (k : ℝ) * (M : ℝ) ^ 2
  have hbound (i : ℕ) : ‖PowerSeries.coeff k (analyticTaylor (-1) (f i))‖ ≤
      B * (((i : ℝ) + 1) ^ 2)⁻¹ := by
    have hx := tailWeight_pos M i
    let b := if positive then i + k else 2 * M + i
    have hkp : (0 : ℝ) < k.factorial := by positivity
    rw [coeff_analyticTaylor, norm_div, Real.norm_eq_abs (k.factorial : ℝ), abs_of_pos hkp]
    have hb : (b.choose k : ℝ) ≤ Real.exp (k : ℝ) * (tailWeight M i / M) ^ k :=
      tail_choose_bound M i k hM hk b (by dsimp [b]; split <;> simp)
    calc
      _ ≤ (|A i| * ((k.factorial : ℝ) * (b.choose k : ℝ))) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (norm_tailTerm_derivative_le positive M A i k hxe) hkp.le
      _ = |A i| * (b.choose k : ℝ) := by field_simp
      _ ≤ (U * ((M : ℝ) / tailWeight M i) ^ m) *
          (Real.exp (k : ℝ) * (tailWeight M i / M) ^ k) :=
        mul_le_mul (hA i) hb (Nat.cast_nonneg _) (by positivity)
      _ = U * Real.exp (k : ℝ) * ((M : ℝ) / tailWeight M i) ^ (m - k) := by
        have hMp : (0 : ℝ) < M := by exact_mod_cast hM
        have he' := cancel_tailWeight (M := M) (t := i) (show k ≤ m by omega)
        have hq : ((M : ℝ) / tailWeight M i) ^ m * (tailWeight M i / M) ^ k =
            ((M : ℝ) / tailWeight M i) ^ (m - k) := by
          rw [div_pow (tailWeight M i), ← mul_div_assoc, he', mul_div_cancel_left₀ _ (pow_ne_zero _ hMp.ne')]
        calc
          _ = U * Real.exp (k : ℝ) *
              (((M : ℝ) / tailWeight M i) ^ m * (tailWeight M i / M) ^ k) := by ring
          _ = _ := by rw [hq]
      _ ≤ _ := by
        dsimp [B]
        rw [mul_assoc (U * Real.exp (k : ℝ))]
        exact mul_le_mul_of_nonneg_left (tailWeight_majorant hM hm i) (by positivity)
  have hB := summable_tailPSeries.mul_left B
  have habs := hB.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  change |∑' i, PowerSeries.coeff k (analyticTaylor (-1) (f i))| ≤ B * ∑' t : ℕ, (((t : ℝ) + 1) ^ 2)⁻¹
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hbound hB)

/-- The coefficient bound from the real decay of the differentiated
rational function, applied to each endpoint continuation. -/
theorem tail_coefficients_le {a n M p k m : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (hM : 0 < M) (hn : n ≤ M)
    (hk : 2 * M ≤ k) (hm : k + 2 ≤ m) {U : ℝ} (hU : 0 ≤ U)
    (hA : ∀ t : ℝ, (M : ℝ) + 1 / 2 ≤ |t| →
      |differentiatedRational c p t| ≤ U * ((M : ℝ) / |t|) ^ m) :
    |PowerSeries.coeff k (analyticTaylor (-1) (positiveTail c M p))| ≤
        U * Real.exp (k : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum ∧
      |PowerSeries.coeff k (analyticTaylor (-1) (negativeTail c M p))| ≤
        U * Real.exp (k : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum := by
  constructor
  · apply normalized_tail_bound true hM hk hm (fun i ↦ differentiatedRational c p (tailWeight M i)) hU
    · intro i
      have he := hA (tailWeight M i) (by rw [abs_of_pos (tailWeight_pos M i)]; unfold tailWeight; linarith [Nat.cast_nonneg (α := ℝ) i])
      rwa [abs_of_pos (tailWeight_pos M i)] at he
    · intro z hz
      exact analyticAt_positiveTail c M p (neg_of_mem_closure_tailInterval hz)
    · intro z hz
      have hz' : 1 < |z| := by
        change z ∈ Ioo (-2 : ℝ) (-1) at hz
        rw [abs_of_neg (by linarith [hz.2])]
        linarith [hz.2]
      exact (hasSum_positiveTail c M p hz').tsum_eq.symm
  · apply normalized_tail_bound false hM hk hm (fun i ↦ differentiatedRational c p (-tailWeight M i)) hU
    · intro i
      have he := hA (-tailWeight M i) (by rw [abs_neg, abs_of_pos (tailWeight_pos M i)]; unfold tailWeight; linarith [Nat.cast_nonneg (α := ℝ) i])
      rwa [abs_neg, abs_of_pos (tailWeight_pos M i)] at he
    · intro z hz
      exact analyticAt_negativeTail c M p (neg_of_mem_closure_tailInterval hz)
    · intro z hz
      have hz' : |z| < 1 := by
        change z ∈ Ioo (-1 : ℝ) (-(1 / 2)) at hz
        rw [abs_of_neg (by linarith [hz.2])]
        linarith [hz.1]
      exact (hasSum_negativeTail c hn p hz').tsum_eq.symm

end EvenBeta
