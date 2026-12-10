module

public import EvenBeta.BetaRows
public import EvenBeta.TrimPoles
public import EvenBeta.RationalRate
public import EvenBeta.RationalTailBound
public import EvenBeta.TailJetBound
public import EvenBeta.TailRowIdentity

@[expose] public section

/-! Choose the partial fractions for each admissible index and form the
integer rows. Both estimates use the same coefficient array. -/

namespace EvenBeta

open Filter
open scoped Topology Polynomial

noncomputable def admissibleHeight (q j : ℕ) : ℝ :=
  rationalHeight (25 * q) (50 * j) (12 * (50 * j))
    (geometricBins (r : ℝ) ((laurentCutoff q - 12) * (50 * j)))

structure AdmissibleInput (q j : ℕ) where
  b : ℕ
  bpos : 0 < b
  b_le : b ≤ 25 * q
  c : Fin b × Fin (50 * j + 1) → ℤ
  highest : polePolynomial c ⟨b - 1, by omega⟩ ≠ 0
  height_ge : 1 ≤ admissibleHeight q j
  height_bound : ∀ ij, |(c ij : ℝ)| ≤ admissibleHeight q j
  laurent_zero : ∀ l < 12 * (50 * j), laurentCoeff c l = 0
  laurent_bound : ∀ l ≥ 12 * (50 * j), |(laurentCoeff c l : ℝ)| ≤
    admissibleHeight q j * (laurentHeight (25 * q) (50 * j) l : ℝ) *
      (r : ℝ) ^ l / (r : ℝ) ^ (laurentCutoff q * (50 * j))

theorem admissibleInput_nonempty {q j : ℕ} (hq : 0 < q) (hj : 0 < j)
    (hΩ : 12 ≤ laurentCutoff q) : Nonempty (AdmissibleInput q j) := by
  let n := 50 * j
  let a := 25 * q
  let m := 12 * n
  let u := (laurentCutoff q - 12) * n
  let G := geometricBins (r : ℝ) u
  let H := admissibleHeight q j
  have hn : 0 < n := by omega
  have ha : 12 < a := by omega
  have hm : m < a * (n + 1) := by
    exact (Nat.mul_lt_mul_of_pos_right ha hn).trans_le (Nat.mul_le_mul_left _ (Nat.le_succ n))
  obtain ⟨c, hc, hcoeff, hzero, hsmall, hall⟩ := exists_quantitative_laurent hn hm G
  have hH : rationalHeight a n m G = H := rfl
  rw [hH] at hcoeff hsmall hall
  have hp : ∃ ij, c ij ≠ 0 := by contrapose! hc; funext ij; exact hc ij
  have hH₁ : 1 ≤ H := by
    obtain ⟨ij, hij⟩ := hp
    have hi : (1 : ℤ) ≤ |c ij| := Int.add_one_le_of_lt (abs_pos.mpr hij)
    exact (by exact_mod_cast hi : (1 : ℝ) ≤ (|c ij| : ℝ)).trans (hcoeff ij)
  obtain ⟨b, hb, hba, c', hc', hp', hl⟩ := exists_trim_poles c hc
  refine ⟨⟨b, hb, hba, c', hp', hH₁, ?_, ?_, ?_⟩⟩
  · intro ij
    rw [hc']
    simpa only [Int.cast_abs] using hcoeff (Fin.castLE hba ij.1, ij.2)
  · intro ν hν
    rw [hl, hzero ν hν]
  · intro ν hν
    have hr : 1 ≤ (r : ℝ) := by norm_num [r]
    have hrp : 0 < (r : ℝ) := by linarith
    have hT : laurentCutoff q * n = m + u := by
      dsimp [m, u]
      rw [← Nat.add_mul, Nat.add_sub_of_le hΩ]
    have hmain : |(laurentCoeff c ν : ℝ)| ≤
        H * (laurentHeight a n ν : ℝ) * (r : ℝ) ^ ν / (r : ℝ) ^ (laurentCutoff q * n) := by
      by_cases hν' : ν < m + u
      · let p : Fin u := ⟨ν - m, by omega⟩
        have hp' : m + p.val = ν := by dsimp [p]; omega
        have hs := hsmall p
        rw [hp'] at hs
        have hbin : (r : ℝ) ^ (u - p.val) ≤ (G p : ℝ) := by
          exact Nat.le_ceil _
        have he : |(laurentCoeff c ν : ℝ)| * (r : ℝ) ^ (u - p.val) ≤
            H * (laurentHeight a n ν : ℝ) :=
          (mul_le_mul_of_nonneg_left hbin (abs_nonneg _)).trans
            hs.le
        have hdiff : laurentCutoff q * n = ν + (u - p.val) := by omega
        rw [hdiff, pow_add, le_div_iff₀ (by positivity)]
        calc
          _ = (|(laurentCoeff c ν : ℝ)| * (r : ℝ) ^ (u - p.val)) * (r : ℝ) ^ ν := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
      · have he : (r : ℝ) ^ (laurentCutoff q * n) ≤ (r : ℝ) ^ ν :=
          pow_le_pow_right₀ hr (by omega)
        rw [le_div_iff₀ (pow_pos hrp _)]
        exact mul_le_mul (by simpa only [Int.cast_abs] using hall ν) he (by positivity) (by positivity)
    rw [hl]
    exact hmain

noncomputable def admissibleInput (q j : ℕ) (hq : 0 < q) (hj : 0 < j) (hΩ : 12 ≤ laurentCutoff q) :
    AdmissibleInput q j := (admissibleInput_nonempty hq hj hΩ).some


theorem admissibleInput_value_bound {q j : ℕ} (hj : 0 < j) (I : AdmissibleInput q j)
    {p k : ℕ} (hp : p ≤ 9 * q) (hk₀ : 2 * (195 * j) + 1 ≤ k) (hk : k < 529 * j) :
    |∑ v : Fin (34 * q / 2 + 1),
      (integerBetaRow (h := 9 * q) I.c (195 * j) p k (34 * q) v : ℝ) * betaTarget (34 * q) v| ≤
      (scaledDelta (34 * q) (529 * j) : ℝ) *
        (2 * (rationalTailFactor (25 * q) (50 * j) (9 * q) (195 * j) (12 * (50 * j)) : ℝ) *
          ((195 * j : ℕ) : ℝ) ^ 2 * tailPSeriesSum) *
        admissibleHeight q j * Real.exp ((529 * j : ℕ) : ℝ) /
          (r : ℝ) ^ (laurentCutoff q * (50 * j)) := by
  let M := 195 * j
  let n := 50 * j
  let L := admissibleHeight q j
  let d := I.b + 9 * q
  let R := rationalTailFactor (25 * q) n (9 * q) M (12 * n)
  let U := L * R / (r : ℝ) ^ (laurentCutoff q * n)
  have hM : 0 < M := by omega
  have hn : 0 < n := by omega
  have hMn : n ≤ M := by omega
  have hL : 0 ≤ L := le_trans (by norm_num) I.height_ge
  have hrp : (0 : ℝ) < (r : ℝ) := by norm_num [r]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hMa : (M : ℝ) = (r : ℝ) * n := by dsimp [M, n]; push_cast; norm_num [r]; ring
  have htail := tail_coefficients_le I.c hM hMn (by omega : 2 * M ≤ k) (by omega : k + 2 ≤ 12 * n)
    hU (fun t ht ↦ abs_differentiatedRational_le I.c hn hM (by norm_num [r]) hL hMa hp
      I.laurent_zero I.laurent_bound ht)
  have hD : d ≤ 34 * q := by have := I.b_le; dsimp [d]; omega
  rw [integerBetaRow_value I.c hD, coeff_analyticTaylor_tailRowValue I.c hMn hp (by omega),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (scaledDelta d k : ℝ))]
  have hdiff := (abs_sub _ _).trans (add_le_add htail.1 htail.2)
  have hs : (scaledDelta d k : ℝ) ≤ scaledDelta (34 * q) (529 * j) := by
    exact_mod_cast scaledDelta_le hD hk.le
  have he : Real.exp (k : ℝ) ≤ Real.exp ((529 * j : ℕ) : ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hk.le)
  calc
    _ ≤ (scaledDelta (34 * q) (529 * j) : ℝ) *
        (U * Real.exp (k : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum +
          U * Real.exp (k : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum) :=
      mul_le_mul hs hdiff (abs_nonneg _) (by positivity)
    _ ≤ (scaledDelta (34 * q) (529 * j) : ℝ) *
        (U * Real.exp ((529 * j : ℕ) : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum +
          U * Real.exp ((529 * j : ℕ) : ℝ) * (M : ℝ) ^ 2 * tailPSeriesSum) := by
      have hs' := tailPSeriesSum_nonneg
      gcongr
    _ = _ := by dsimp [U, R, n, L, M]; ring

end EvenBeta
