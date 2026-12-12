module

public import ShiftedEvenBeta.Certificates
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace ShiftedEvenBeta.LogCheck

def scale : ℕ := 10^12

/-- Integer arithmetic with directed rounding: every summand is rounded down. -/
def approx (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => approx a b m + (2*scale*a^(2*m+1))/(b^(2*m+1)*(2*m+1))

def low (n : ℕ) : ℕ :=
  let j := n.log2
  let d := 2^j
  approx (n-d) (n+d) 14 + j * approx 1 3 14

def high (n : ℕ) : ℕ := low n + 15 * (n.log2 + 1)

private theorem round_down {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨(le_div_iff₀ hb').mpr (by exact_mod_cast Nat.div_mul_le_self a b),
    (div_lt_iff₀ hb').mpr ?_⟩
  rw [add_mul, one_mul]
  exact_mod_cast Nat.lt_div_mul_add (a := a) hb

private theorem approx_bounds (a b m : ℕ) (hb : 0 < b) :
    let z : ℝ := (a : ℝ) / b
    let sm := 2 * (scale : ℝ) * ∑ i ∈ Finset.range m, z ^ (2*i+1) / (2*(i : ℝ)+1)
    (approx a b m : ℝ) ≤ sm ∧ sm ≤ (approx a b m : ℝ) + m := by
  dsimp only
  induction m with
  | zero => simp [approx]
  | succ m ih =>
    let N := 2 * scale * a^(2*m+1)
    let D := b^(2*m+1)*(2*m+1)
    have h := round_down (a := N) (b := D) (by dsimp [D]; positivity)
    have he : (N : ℝ) / D =
        2 * (scale : ℝ) * (((a : ℝ) / b) ^ (2*m+1) / (2*(m : ℝ)+1)) := by
      simp only [N, D, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
        div_pow, div_div, ← mul_div_assoc]
    rw [he] at h
    rw [show approx a b (m+1) = approx a b m + N / D from rfl, Nat.cast_add,
      Finset.sum_range_succ, mul_add (2 * (scale : ℝ)), Nat.cast_succ]
    exact ⟨add_le_add ih.1 h.1, by linarith only [ih.2, h.2]⟩

private theorem approx_log_bounds {a b : ℕ} (hb : 0 < b) (hab : 3 * a ≤ b) :
    let z : ℝ := (a : ℝ) / b
    (approx a b 14 : ℝ) ≤ (scale : ℝ) * Real.log ((1+z)/(1-z)) ∧
    (scale : ℝ) * Real.log ((1+z)/(1-z)) ≤ (approx a b 14 : ℝ) + 15 := by
  let z : ℝ := (a : ℝ) / b
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ 1/3 := by
    have h : (3 : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    apply (div_le_iff₀ (show (0 : ℝ) < b by exact_mod_cast hb)).mpr
    linarith
  have hz₂ : z < 1 := by linarith
  have hterm : z ^ 29 ≤ (1/3 : ℝ) ^ 29 := pow_le_pow_left₀ hz hz₁ _
  have hsq : z ^ 2 ≤ (1/3 : ℝ) ^ 2 := pow_le_pow_left₀ hz hz₁ _
  have htail : (2 * (scale : ℝ)) * (z ^ 29 / (1-z^2)) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hterm (by norm_num) (by linarith : 1-(1/3:ℝ)^2 ≤ 1-z^2)) (by positivity))
    norm_num [scale]
  have hl := Real.sum_range_le_log_div hz hz₂ 14
  have hu := Real.log_div_le_sum_range_add hz hz₂ 14
  have hs : 0 ≤ 2 * (scale : ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hl hs
  have h₂ := mul_le_mul_of_nonneg_left hu hs
  have hp := approx_bounds a b 14 hb
  dsimp only at hp
  change (approx a b 14 : ℝ) ≤ (scale : ℝ) * Real.log ((1+z)/(1-z)) ∧ _
  rw [← mul_assoc, show 2 * (scale : ℝ) * (1/2) = scale by ring] at h₁ h₂
  rw [mul_add] at h₂
  exact ⟨hp.1.trans h₁, h₂.trans (by linarith [hp.2, htail])⟩

theorem low_high_bounds {n : ℕ} (hn : 0 < n) :
    (low n : ℝ) ≤ (scale : ℝ) * Real.log n ∧ (scale : ℝ) * Real.log n ≤ (high n : ℝ) := by
  let j := n.log2
  let d : ℕ := 2^j
  have hd : 0 < d := by dsimp [d]; positivity
  have hdn : d ≤ n := by simpa only [d, j, Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 hn.ne'
  have hnd : n < 2*d := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [← Nat.log2_eq_log_two, pow_succ, mul_comm] at h
    exact h
  have h₁ := approx_log_bounds (a := n-d) (b := n+d) (by omega) (by omega)
  have h₂ := approx_log_bounds (a := 1) (b := 3) (by decide) (by decide)
  dsimp only at h₁ h₂
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 + ((n-d : ℕ) : ℝ) / ((n+d : ℕ) : ℝ)) /
      (1 - ((n-d : ℕ) : ℝ) / ((n+d : ℕ) : ℝ)) = (n : ℝ) / d := by
    push_cast [Nat.cast_sub hdn]
    have h : (n : ℝ) + d ≠ 0 := by positivity
    have h' : 1 - ((n : ℝ) - d) / ((n : ℝ) + d) ≠ 0 := by
      rw [sub_ne_zero]
      intro hz
      have hzz := (eq_div_iff h).mp hz
      linarith
    field_simp [hd'.ne', h, h']
    ring
  rw [he, Real.log_div hn'.ne' hd'.ne', show (d : ℝ) = (2 : ℝ)^j by simp [d], Real.log_pow] at h₁
  norm_num at h₂
  have h₂l := mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg (α := ℝ) j)
  have h₂u := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg (α := ℝ) j)
  change ((approx (n-d) (n+d) 14 + j*approx 1 3 14 : ℕ) : ℝ) ≤ _ ∧ _ ≤
    ((approx (n-d) (n+d) 14 + j*approx 1 3 14 + 15*(j+1) : ℕ) : ℝ)
  push_cast
  constructor <;> nlinarith only [h₁.1, h₁.2, h₂l, h₂u]

/-- Enclose the scaled logarithm of a positive integer. The endpoints
stay small even when the argument has hundreds of thousands of digits. -/
structure Bounds (n l h : ℕ) : Prop where
  pos : 0 < n
  lower : (l : ℝ) ≤ scale * Real.log n
  upper : (scale : ℝ) * Real.log n ≤ h

variable {n m l h u v : ℕ}

theorem bounds (n : ℕ) (hn : 0 < n) : Bounds n (low n) (high n) :=
  ⟨hn, (low_high_bounds hn).1, (low_high_bounds hn).2⟩

theorem Bounds.mul (a : Bounds n l h) (b : Bounds m u v) :
    Bounds (n*m) (l+u) (h+v) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  refine ⟨Nat.mul_pos a.pos b.pos, ?_, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul hn hm, mul_add, Nat.cast_add]
    exact add_le_add a.lower b.lower
  · rw [Nat.cast_mul, Real.log_mul hn hm, mul_add, Nat.cast_add]
    exact add_le_add a.upper b.upper

theorem Bounds.pow (a : Bounds n l h) (k : ℕ) : Bounds (n^k) (k*l) (k*h) := by
  refine ⟨pow_pos a.pos _, ?_, ?_⟩
  · rw [Nat.cast_pow, Real.log_pow, mul_left_comm, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left a.lower (Nat.cast_nonneg k)
  · rw [Nat.cast_pow, Real.log_pow, mul_left_comm, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left a.upper (Nat.cast_nonneg k)

theorem Bounds.lt (a : Bounds n l h) (b : Bounds m u v) (test : h < u) : n < m := by
  by_contra! hmn
  have he := Real.log_le_log (Nat.cast_pos.mpr b.pos) (Nat.cast_le.mpr hmn)
  exact (not_lt_of_ge ((b.lower.trans (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg scale))).trans a.upper)) (Nat.cast_lt.mpr test)

end ShiftedEvenBeta.LogCheck
