module

public import EvenBeta.DerivativeLaurent
public import EvenBeta.RationalConstruction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A single geometric majorant handles the entire nonzero Laurent series.
Its ratio is (M/(M+1/2)). Summing it costs only a polynomial in (M)
when the pole and derivative cutoffs are fixed. -/

namespace EvenBeta

/-- The polynomial factor in the uniform bound for the differentiated
partial fractions. -/
def rationalTailFactor (a n h M m : ℕ) : ℕ :=
  a * (n + 1) * h.factorial * (m + 1) ^ (a + h) *
    (a + h).factorial * (2 * M + 1) ^ (a + h + 1)

private theorem combined_binomial_majorant (m k d : ℕ) :
    ((m + k + 1 : ℕ) : ℝ) ^ d ≤
      ((m + 1 : ℕ) : ℝ) ^ d * ((d.factorial : ℝ) * ((k + d).choose d : ℝ)) := by
  have hk : (m + k + 1) ≤ (m + 1) * (k + 1) := by
    nlinarith only [Nat.zero_le (m * k)]
  have he : (k + 1) ^ d ≤ d.factorial * (k + d).choose d := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.pow_succ_le_ascFactorial _ _
  calc
    _ ≤ (((m + 1) * (k + 1) : ℕ) : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _
    _ = ((m + 1 : ℕ) : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d := by rw [Nat.cast_mul, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

theorem abs_differentiatedRational_le {a aMax n h M m T p : ℕ}
    (c : Fin a × Fin (n + 1) → ℤ) (hn : 0 < n) (hM : 0 < M)
    {r L : ℝ} (hr : 1 < r) (hL : 0 ≤ L) (hMr : (M : ℝ) = r * n) (hp : p ≤ h)
    (hz : ∀ ν < m, laurentCoeff c ν = 0)
    (hc : ∀ ν ≥ m, |(laurentCoeff c ν : ℝ)| ≤
      L * (laurentHeight aMax n ν : ℝ) * r ^ ν / r ^ T)
    {t : ℝ} (ht : (M : ℝ) + 1 / 2 ≤ |t|) :
    |differentiatedRational c p t| ≤
      L * rationalTailFactor aMax n h M m / r ^ T * ((M : ℝ) / |t|) ^ m := by
  let x := |t|
  let ρ := (M : ℝ) / ((M : ℝ) + 1 / 2)
  let d := aMax + h
  have hX : (M : ℝ) + 1 / 2 ≤ x := ht
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hMo : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 0 < x := by linarith
  have hxo : 1 ≤ x := by linarith
  have hrp : 0 < r := by linarith
  have hρ : 0 ≤ ρ := by positivity
  have hρ' : ‖ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ]
    exact (div_lt_one₀ (by positivity)).mpr (by linarith)
  have hfrac : (M : ℝ) / x ≤ ρ := by
    exact div_le_div_of_nonneg_left hMp.le (by positivity) ht
  have hfrac₁ : (M : ℝ) / x ≤ 1 := by apply (div_le_one₀ hx).2; linarith
  have htx : (n : ℝ) < x := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hh := mul_lt_mul_of_pos_right hr hn'
    rw [one_mul, ← hMr] at hh
    linarith
  let f (ν : ℕ) := (-1 : ℝ) ^ p * ((ν + 1).ascFactorial p : ℝ) *
    (laurentCoeff c ν : ℝ) / t ^ (ν + p + 1)
  have hf := hasSum_differentiatedRational c p htx
  change HasSum f _ at hf
  have hf₀ : (∑ ν ∈ Finset.range m, f ν) = 0 := by
    apply Finset.sum_eq_zero
    intro ν hν
    simp [f, hz ν (Finset.mem_range.mp hν)]
  have hfs : HasSum (fun k : ℕ ↦ f (k + m)) (differentiatedRational c p t) :=
    by simpa only [hf₀, sub_zero] using (hasSum_nat_add_iff' (f := f) m).2 hf
  let A := L * (aMax : ℝ) * ((n : ℝ) + 1) * (h.factorial : ℝ) *
    ((m + 1 : ℕ) : ℝ) ^ d * (d.factorial : ℝ) / r ^ T * ((M : ℝ) / x) ^ m
  have hAp : 0 ≤ A := by positivity
  have hmaj (k : ℕ) : ‖f (k + m)‖ ≤ A * ((k + d).choose d : ℝ) * ρ ^ k := by
    let ν := k + m
    have hν : m ≤ ν := by omega
    have hfac : ((ν + 1).ascFactorial p : ℝ) ≤
        (h.factorial : ℝ) * ((ν + 1 : ℕ) : ℝ) ^ h := by
      exact_mod_cast (Nat.ascFactorial_le_factorial_mul_pow (ν + 1) p).trans
        (Nat.mul_le_mul (Nat.factorial_le hp) (Nat.pow_le_pow_right (Nat.succ_pos ν) hp))
    have hratio : (n : ℝ) ^ (ν + 1) * r ^ ν / x ^ (ν + p + 1) ≤
        ((M : ℝ) / x) ^ (ν + 1) := by
      have hrx : 1 ≤ r * x ^ p := by
        simpa using mul_le_mul hr.le (one_le_pow₀ hxo) (zero_le_one) hrp.le
      calc
        _ = ((M : ℝ) / x) ^ (ν + 1) / (r * x ^ p) := by
          rw [hMr, div_pow, mul_pow, show ν + p + 1 = (ν + 1) + p by omega, pow_add,
            pow_succ r ν]
          field_simp
          simp only [pow_add]
        _ ≤ _ := div_le_self (by positivity) hrx
    have hsplit : ((M : ℝ) / x) ^ (ν + 1) ≤ ((M : ℝ) / x) ^ m * ρ ^ k := by
      have hh : ((M : ℝ) / x) ^ (ν + 1) ≤ ((M : ℝ) / x) ^ ν :=
        pow_le_pow_of_le_one (by positivity) hfrac₁ (Nat.le_succ _)
      apply hh.trans
      rw [show ν = m + k by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac _) (by positivity)
    have hbound := hc ν hν
    push_cast [laurentHeight] at hbound
    change ‖f ν‖ ≤ _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((ν + 1).ascFactorial p : ℝ))]
    calc
      _ ≤ (((h.factorial : ℝ) * ((ν + 1 : ℕ) : ℝ) ^ h) *
          (L * ((aMax : ℝ) * ((n : ℝ) + 1) * (((ν : ℝ) + 1) ^ aMax * (n : ℝ) ^ (ν + 1))) *
            r ^ ν / r ^ T)) / x ^ (ν + p + 1) := by
        exact div_le_div_of_nonneg_right (mul_le_mul hfac hbound (abs_nonneg _) (by positivity)) (by positivity)
      _ = (L * (aMax : ℝ) * ((n : ℝ) + 1) * (h.factorial : ℝ) / r ^ T) *
          (((m + k + 1 : ℕ) : ℝ) ^ d) * ((n : ℝ) ^ (ν + 1) * r ^ ν / x ^ (ν + p + 1)) := by
        rw [show m + k + 1 = ν + 1 by omega, Nat.cast_succ, show d = aMax + h from rfl, pow_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul (combined_binomial_majorant m k d) (hratio.trans hsplit)
          (by positivity) (by positivity)
        have hg := mul_le_mul_of_nonneg_left hh
          (by positivity : 0 ≤ L * (aMax : ℝ) * ((n : ℝ) + 1) * (h.factorial : ℝ) / r ^ T)
        convert hg using 1 <;> (try dsimp [A]) <;> ring
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one d hρ'
  have hG := hgeom.mul_left A
  have hG' : HasSum (fun k : ℕ ↦ A * ((k + d).choose d : ℝ) * ρ ^ k)
      (A * (1 - ρ)⁻¹ ^ (d + 1)) := by
    simpa only [mul_assoc, one_div, inv_pow] using hG
  have habs := hG'.summable.of_nonneg_of_le (fun k ↦ norm_nonneg (f (k + m))) hmaj
  calc
    _ ≤ ∑' k : ℕ, ‖f (k + m)‖ := by
      rw [← hfs.tsum_eq, ← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm habs
    _ ≤ A * (1 - ρ)⁻¹ ^ (d + 1) := by
      rw [← hG'.tsum_eq]
      apply habs.tsum_le_tsum hmaj hG'.summable
    _ = _ := by
      change A * (1 - ρ)⁻¹ ^ (d + 1) =
        L * rationalTailFactor aMax n h M m / r ^ T * ((M : ℝ) / x) ^ m
      have hR : (1 - ρ)⁻¹ = (2 : ℝ) * M + 1 := by
        dsimp [ρ]
        have he : 1 - (M : ℝ) / ((M : ℝ) + 1 / 2) = 1 / (2 * M + 1) := by
          field_simp
          ring
        rw [he, one_div, inv_inv]
      rw [hR]
      unfold rationalTailFactor
      push_cast
      dsimp [A, d]
      push_cast
      ring

end EvenBeta
