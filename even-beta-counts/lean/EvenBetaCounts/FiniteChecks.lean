module

public import EvenBetaCounts.Endpoints
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace EvenBetaCounts.FiniteCheck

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

def halfEndpoint (k : ℕ) : ℕ :=
  (totientSum k * (66*scale + 45*high k) + (2*scale-1)) / (2*scale)

private def endpointCertificate (k : ℕ) : Prop := 0 < halfEndpoint k ∧
  (halfEndpoint k - 1) * (2*scale) < totientSum k * (66*scale + 45 * low k)

private instance (k : ℕ) : Decidable (endpointCertificate k) := by
  unfold endpointCertificate
  exact instDecidableAnd

private theorem endpoint_eq_of_certificate {k : ℕ} (hk : 0 < k) (h : endpointCertificate k) :
    countEndpoint k = 2 * halfEndpoint k := by
  have hsc : (0 : ℝ) < scale := by norm_num [scale]
  have hU : totientSum k * (66*scale + 45*high k) ≤ halfEndpoint k * (2*scale) := by
    let A := totientSum k * (66*scale + 45*high k)
    let M := 2*scale
    have hm : 0 < M := by norm_num [M, scale]
    have hr := Nat.lt_div_mul_add (a := A + (M-1)) hm
    change A ≤ (A + (M-1)) / M * M
    omega
  obtain ⟨hp, hL⟩ := h
  have hL' : ((halfEndpoint k - 1 : ℕ) : ℝ) * (2 * (scale : ℝ)) <
      (totientSum k : ℝ) * (66 * (scale : ℝ) + 45 * (low k : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hL
  have hU' : (totientSum k : ℝ) * (66 * (scale : ℝ) + 45 * (high k : ℝ)) ≤
      (halfEndpoint k : ℝ) * (2 * (scale : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hU
  obtain ⟨hl, hu⟩ := low_high_bounds hk
  unfold countEndpoint
  congr 1
  apply (Nat.ceil_eq_iff hp.ne').mpr
  constructor
  · refine lt_of_mul_lt_mul_right (a := 2 * (scale : ℝ)) ?_ (by positivity)
    apply hL'.trans_le
    calc
      _ ≤ (totientSum k : ℝ) * (66 * (scale : ℝ) + 45 * ((scale : ℝ) * Real.log k)) := by gcongr
      _ = _ := by ring
  · refine le_of_mul_le_mul_right (a := 2 * (scale : ℝ)) ?_ (by positivity)
    apply le_trans _ hU'
    calc
      _ = (totientSum k : ℝ) * (66 * (scale : ℝ) + 45 * ((scale : ℝ) * Real.log k)) := by ring
      _ ≤ _ := by gcongr

private def sqCertificate (s k : ℕ) : Prop :=
  968 * s * scale < 6615 * k^2 * low s

private instance (s k : ℕ) : Decidable (sqCertificate s k) := by
  unfold sqCertificate
  exact Nat.decLt _ _

private theorem countBound_lt_of_certificate {s k : ℕ} (hs : 3 ≤ s) (h : sqCertificate s k) :
    countBound s < (k : ℝ) := by
  have h' : 968 * (s : ℝ) * (scale : ℝ) < 6615 * (k : ℝ)^2 * (low s : ℝ) := by
    unfold sqCertificate at h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr h
  have hscale : (0 : ℝ) < scale := by norm_num [scale]
  have hle := (low_high_bounds (show 0 < s by omega)).1
  have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 6615 * (k : ℝ)^2 by positivity)
  have htest : (968 / 6615 : ℝ) * s < (k : ℝ)^2 * Real.log s := by
    refine lt_of_mul_lt_mul_right (a := 6615 * (scale : ℝ)) ?_ (by positivity)
    convert h'.trans_le hle' using 1 <;> ring
  have hpi : Real.pi ≤ 22/7 := Real.pi_lt_d4.le.trans (by norm_num)
  have hc := pow_le_pow_left₀ Real.pi_pos.le hpi 2
  apply countBound_lt_of_sq hs
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg s)) htest
  linarith only [hc]

-- Kernel evaluation checks exactly the finite list, without an external oracle.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem unrounded_certificates : (List.range 230).all (fun i ↦
    let k := i+26
    decide (endpointCertificate k ∧ 3 ≤ 2 * halfEndpoint k - 2 ∧
      sqCertificate (2 * halfEndpoint k - 2) (k-1))) = true := by decide

theorem countBound_before_uniform_endpoint {k : ℕ} (hlo : 26 ≤ k) (hhi : k ≤ 255) :
    countBound (countEndpoint k - 2) < ((k-1 : ℕ) : ℝ) := by
  have hi : k-26 ∈ List.range 230 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp unrounded_certificates _ hi
  have he : k - 26 + 26 = k := by omega
  rw [he] at h
  obtain ⟨hc, hs, hsq⟩ := of_decide_eq_true h
  rw [endpoint_eq_of_certificate (by omega) hc]
  exact countBound_lt_of_certificate hs hsq

/-- The first nine entries use the sharper cutoffs. -/
def roundedEndpoint (k : ℕ) : ℕ :=
  match k with
  | 2 => 160
  | 3 => 364
  | 4 => 588
  | 5 => 1030
  | 6 => 1296
  | 7 => 1992
  | 8 => 2502
  | 9 => 3260
  | 10 => 3828
  | _ => 2 * halfEndpoint k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem rounded_certificates : (List.range 23).all (fun i ↦
    let k := i+3
    decide ((11 ≤ k → endpointCertificate k) ∧ 3 ≤ roundedEndpoint k - 2 ∧
      sqCertificate (roundedEndpoint k - 2) k)) = true := by decide

private theorem rounded_cert {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 25) :
    (11 ≤ k → endpointCertificate k) ∧ 3 ≤ roundedEndpoint k - 2 ∧
      sqCertificate (roundedEndpoint k - 2) k := by
  have hi : k-3 ∈ List.range 23 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp rounded_certificates _ hi
  have he : k - 3 + 3 = k := by omega
  rw [he] at h
  exact of_decide_eq_true h

theorem countBound_before_rounded_endpoint {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ 25) :
    countBound (roundedEndpoint k - 2) < (k : ℝ) :=
  countBound_lt_of_certificate (rounded_cert h₁ h₂).2.1 (rounded_cert h₁ h₂).2.2

theorem roundedEndpoint_eq_countEndpoint {k : ℕ} (hlo : 11 ≤ k) (hhi : k ≤ 25) :
    roundedEndpoint k = countEndpoint k := by
  rw [endpoint_eq_of_certificate (by omega) ((rounded_cert (by omega) hhi).1 hlo)]
  unfold roundedEndpoint
  split <;> omega

theorem countEndpoint_twenty_five : countEndpoint 25 = 42170 := by
  rw [← roundedEndpoint_eq_countEndpoint (by decide : 11 ≤ 25) (by decide)]
  decide

end EvenBetaCounts.FiniteCheck
