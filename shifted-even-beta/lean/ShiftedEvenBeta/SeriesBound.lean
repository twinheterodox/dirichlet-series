module

public import ShiftedEvenBeta.Differentiation

@[expose] public section

namespace ShiftedEvenBeta

open PowerSeries Finset

/-- Coefficient bounds for the Taylor series. The parameter R adds
under multiplication, so taking a fixed coefficient costs only a
polynomial in the number of factors. -/
structure Major (f : PowerSeries ℚ) (A R : ℚ) : Prop where
  amp : 0 ≤ A
  rate : 0 ≤ R
  bound : ∀ k, |coeff k f| ≤ A * R^k

namespace Major

variable {f g : PowerSeries ℚ} {A B R T : ℚ}

theorem mono (h : Major f A R) (ha : A ≤ B) (hr : R ≤ T) : Major f B T :=
  ⟨h.amp.trans ha, h.rate.trans hr, fun k ↦ (h.bound k).trans
    (mul_le_mul ha (pow_le_pow_left₀ h.rate hr k) (pow_nonneg h.rate _) (h.amp.trans ha))⟩

theorem mul (hf : Major f A R) (hg : Major g B T) : Major (f*g) (A*B) (R+T) := by
  refine ⟨mul_nonneg hf.amp hg.amp, add_nonneg hf.rate hg.rate, ?_⟩
  intro k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i f * coeff j g), add_pow, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have hki : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : (1:ℚ) ≤ k.choose i := by exact_mod_cast Nat.choose_pos hki
  rw [abs_mul]
  have ha := hf.amp
  have hb := hg.amp
  have hr := hf.rate
  have ht := hg.rate
  calc
    _ ≤ (A*R^i)*(B*T^(k-i)) := mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) (by positivity)
    _ = A * B * (R ^ i * T ^ (k - i) * 1) := by ring
    _ ≤ _ := by gcongr

theorem constant (x : ℚ) : Major (C x) |x| 0 := by
  refine ⟨abs_nonneg _, le_rfl, ?_⟩
  intro k
  rw [coeff_C]
  by_cases h : k = 0
  · simp [h]
  · simp [h]

theorem one : Major 1 1 0 := by simpa using constant 1

theorem pow (hf : Major f A R) (n : ℕ) : Major (f^n) (A^n) (n*R) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

theorem prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℚ} {A R : ι → ℚ}
    (h : ∀ i ∈ s, Major (f i) (A i) (R i)) :
    Major (∏ i ∈ s, f i) (∏ i ∈ s, A i) (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℚ} {A : ι → ℚ}
    (hr : 0 ≤ R) (h : ∀ i ∈ s, Major (f i) (A i) R) :
    Major (∑ i ∈ s, f i) (∑ i ∈ s, A i) R := by
  refine ⟨sum_nonneg fun i hi ↦ (h i hi).amp, hr, ?_⟩
  intro k
  rw [map_sum, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ (h i hi).bound k)

theorem linear {x : ℚ} (hx : 0 < x) (hr : 1 ≤ x * R) :
    Major (X + C x) x R := by
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right (zero_le_one.trans hr) hx
  refine ⟨hx.le, hR, ?_⟩
  intro k
  rw [map_add, coeff_X, coeff_C]
  by_cases h : k = 0
  · simp [h, abs_of_pos hx]
  by_cases h' : k = 1
  · simpa [h'] using hr
  simp only [h, h', ite_false, add_zero, abs_zero]
  positivity

theorem inverse_linear {x : ℚ} (hx : 1 ≤ x) : Major (X + C x)⁻¹ x⁻¹ 1 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have he : (X + C x : PowerSeries ℚ)⁻¹ = inverseBlock x 1 := by
    have h := inverseBlock_mul hx'.ne' (by decide : 0 < 1)
    rw [pow_one] at h
    have hu : constantCoeff (X + C x) ≠ 0 := by simp [hx'.ne']
    calc
      _ = inverseBlock x 1 * (X + C x) * (X + C x)⁻¹ := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]
  rw [he]
  refine ⟨by positivity, zero_le_one, ?_⟩
  intro k
  rw [inverseBlock, coeff_C_mul, coeff_rescale,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (by decide : 0 < 1), coeff_mk,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, abs_mul, abs_pow,
    abs_neg, abs_of_pos (inv_pos.mpr hx'), one_pow, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))

theorem inv_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, prod_insert hi, PowerSeries.mul_inv_rev, ih, mul_comm]

end Major
end ShiftedEvenBeta
