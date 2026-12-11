module

public import EvenBetaCounts.ParameterBounds

@[expose] public section

namespace EvenBetaCounts.SharpParameters

open Finset Real FiniteCheck

private def pf (d : ℕ) := (Icc 2 d).filter (fun p ↦ p.Prime ∧ p ∣ d)

private theorem pf_eq {d : ℕ} (hd : 0 < d) : pf d = d.primeFactors := by
  ext p
  simp only [pf, mem_filter, mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨_, hp, hv⟩
    exact ⟨hp, hv, hd.ne'⟩
  · rintro ⟨hp, hv, _⟩
    exact ⟨⟨hp.two_le, Nat.le_of_dvd hd hv⟩, hp, hv⟩

private def cost (B L : ℕ) := ∑ d ∈ Icc 1 B, d.totient *
  (L * high d + ∑ p ∈ pf d, ((L + (p - 2)) / (p - 1)) * high p)

private theorem cost_bound (B L : ℕ) : (scale : ℝ) * log (normalizer B L) ≤ cost B L := by
  unfold normalizer cost
  rw [Nat.cast_prod, log_prod (fun d hd ↦ Nat.cast_ne_zero.mpr
    (pow_pos (classNormalizer_pos L (mem_Icc.mp hd).1) _).ne'), mul_sum, Nat.cast_sum]
  apply sum_le_sum
  intro d hd
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  have hd₁ : (0 : ℝ) < d := Nat.cast_pos.mpr hd₀
  rw [Nat.cast_pow, log_pow, classNormalizer, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
    log_mul (pow_pos hd₁ _).ne' (prod_pos (fun p hp ↦
      Nat.cast_pos.mpr (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _))).ne',
    log_pow, log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
      (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _).ne'), ← pf_eq hd₀]
  push_cast
  simp only [log_pow]
  have h₁ := (low_high_bounds hd₀).2
  have h₂ : (∑ p ∈ pf d, ((L + (p-2))/(p-1) : ℕ) * ((scale : ℝ) * log p)) ≤
      ∑ p ∈ pf d, ((L + (p-2))/(p-1) : ℕ) * (high p : ℝ) := by
    apply sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (low_high_bounds ((mem_Icc.mp (mem_filter.mp hp).1).1.trans_lt' (by decide))).2
      (Nat.cast_nonneg _)
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) L)) h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [show (∑ p ∈ pf d, ((L + (p-2))/(p-1) : ℕ) * ((scale : ℝ) * log p)) =
      (scale : ℝ) * ∑ p ∈ pf d, ((L + (p-2))/(p-1) : ℕ) * log p by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ ↦ by ring)]
  ring_nf
  exact le_rfl

private def f (B s r u v : ℕ) : ℤ :=
  let D := totientSum B
  let L := 2*r+4
  let S := s+1
  ((4*D : ℕ) : ℤ) * ((high (u+L*v) : ℤ) - low u) +
    (S : ℤ) * ((high (u+r*v) : ℤ) - low (u+(r+4)*v))

private def rate (B s r u v : ℕ) : ℤ :=
  let D := totientSum B
  let L := 2*r+4
  let S := s+1
  ((4*S : ℕ) : ℤ) * ((high 272 : ℤ) - low 25) + 4 * (cost B L : ℤ) +
    ((4*D*L : ℕ) : ℤ) * ((high (L*v+u) : ℤ) - low v) +
    (S : ℤ) * ((r : ℤ) * high r - ((r+4 : ℕ) : ℤ) * low (r+4))

private theorem scaled_log_fraction_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (scale : ℝ) * log ((u : ℝ)/v) ≤ (high u : ℝ) - (low v : ℝ) := by
  rw [log_div (Nat.cast_ne_zero.mpr hu.ne') (Nat.cast_ne_zero.mpr hv.ne'), mul_sub]
  exact sub_le_sub (low_high_bounds hu).2 (low_high_bounds hv).1

private theorem verify_parameters {B s r u v : ℕ} (hr : 3 ≤ r) (hu : 0 < u) (hv : 0 < v)
    (hf : f B s r u v < 0) (hR : rate B s r u v < 0) :
    saddleTest B r (s+1) ((u : ℝ)/v) < 1 ∧ rateTest B r (s+1) ((u : ℝ)/v) < 1 := by
  let D := totientSum B
  let L := 2*r+4
  let S := s+1
  let U := (u : ℝ) / v
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hU : 0 < U := div_pos hu' hv'
  have hsc : (0 : ℝ) < scale := by norm_num [scale]
  have hK : (0 : ℝ) < normalizer B L := Nat.cast_pos.mpr (normalizer_pos B L)
  constructor
  · have ha : (U + L)/U = ((u+L*v : ℕ) : ℝ)/u := by
      dsimp only [U]
      push_cast
      field_simp
    have hb : (U + r)/(U + r + 4) = ((u+r*v : ℕ) : ℝ)/((u+(r+4)*v : ℕ) : ℝ) := by
      dsimp only [U]
      push_cast
      field_simp
      ring
    change ((U + L)/U)^(4*D) * ((U+r)/(U+r+4))^S < 1
    rw [ha, hb]
    apply (log_neg_iff (by positivity)).mp
    have hfc : (f B s r u v : ℝ) < 0 := by exact_mod_cast hf
    have hc₁ := scaled_log_fraction_le (u := u+L*v) (v := u) (by omega) hu
    have hc₂ := scaled_log_fraction_le (u := u+r*v) (v := u+(r+4)*v) (by omega) (by omega)
    have h1 := mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α := ℝ) (4*D))
    have h2 := mul_le_mul_of_nonneg_left hc₂ (Nat.cast_nonneg (α := ℝ) S)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    refine neg_of_mul_neg_right (a := (scale : ℝ)) ?_ hsc.le
    dsimp only [f, D, L, S] at hfc h1 h2 ⊢
    push_cast at hfc h1 h2 ⊢
    linarith only [hfc, h1, h2]
  · have hbase : (68/25 : ℝ) * 4 = ((272 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by norm_num
    have hbase' : (L : ℝ) + U = ((L*v+u : ℕ) : ℝ)/v := by
      dsimp only [U]
      push_cast
      field_simp
    change ((68/25 : ℝ)*4)^(4*S) * (normalizer B L : ℝ)^4 * ((L : ℝ)+U)^(4*D*L) *
      (((r : ℝ)^r) / (((r+4 : ℕ) : ℝ)^(r+4)))^S < 1
    rw [hbase, hbase']
    apply (log_neg_iff (by positivity)).mp
    have hrc : (rate B s r u v : ℝ) < 0 := by exact_mod_cast hR
    have h1 := mul_le_mul_of_nonneg_left (scaled_log_fraction_le
      (u := 272) (v := 25) (by decide) (by decide)) (Nat.cast_nonneg (α := ℝ) (4*S))
    have h2 := cost_bound B L
    have h3 := mul_le_mul_of_nonneg_left (scaled_log_fraction_le
      (u := L*v+u) (v := v) (by omega) hv) (Nat.cast_nonneg (α := ℝ) (4*D*L))
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (low_high_bounds (show 0 < r by omega)).2 (Nat.cast_nonneg (α := ℝ) r))
      (mul_le_mul_of_nonneg_left (low_high_bounds (show 0 < r+4 by omega)).1
        (Nat.cast_nonneg (α := ℝ) (r+4)))) (Nat.cast_nonneg (α := ℝ) S)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
      show log ((r : ℝ)^r / ((r+4 : ℕ) : ℝ)^(r+4)) =
        (r : ℝ) * log (r : ℝ) - ((r+4 : ℕ) : ℝ) * log ((r+4 : ℕ) : ℝ) by
        rw [log_div (by positivity) (by positivity), log_pow, log_pow]]
    refine neg_of_mul_neg_right (a := (scale : ℝ)) ?_ hsc.le
    dsimp only [rate, D, L, S] at hrc h1 h2 h3 h4 ⊢
    push_cast at hrc h1 h3 h4 ⊢
    linarith only [hrc, h1, h2, h3, h4]

private def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2,160,7,21,10000), (3,364,7,3,5000), (4,588,7,7,25000),
   (5,1030,8,29,50000), (6,1296,8,7,20000), (7,1992,7,67,1000000),
   (8,2502,7,47,1000000), (9,3260,7,7,200000), (10,3828,8,11,100000)]

private def rowOK (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (B,s,r,u,v) := row
  decide (0 < B ∧ Even s ∧ 3 ≤ r ∧ 0 < u ∧ 0 < v ∧
    (2*r+4)*totientSum B < s+1 ∧ f B s r u v < 0 ∧ rate B s r u v < 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rows_ok : rows.all rowOK = true := by decide

private theorem entry_in_rows {entry : ℕ × ℕ} (h : entry ∈ sharperEndpoints) :
    ∃ r u v : ℕ, (entry.1,entry.2,r,u,v) ∈ rows := by
  simp only [sharperEndpoints, mem_insert, mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> subst entry
  · exact ⟨7,21,10000,by decide⟩
  · exact ⟨7,3,5000,by decide⟩
  · exact ⟨7,7,25000,by decide⟩
  · exact ⟨8,29,50000,by decide⟩
  · exact ⟨8,7,20000,by decide⟩
  · exact ⟨7,67,1000000,by decide⟩
  · exact ⟨7,47,1000000,by decide⟩
  · exact ⟨7,7,200000,by decide⟩
  · exact ⟨8,11,100000,by decide⟩

/-- The sharper endpoints pass both tests using certified integer arithmetic. -/
theorem sharper_parameter_bounds {entry : ℕ × ℕ} (h : entry ∈ sharperEndpoints) :
    0 < entry.1 ∧ Even entry.2 ∧ ∃ (r : ℕ) (u : ℝ), 3 ≤ r ∧ 0 < u ∧
      (2*r+4)*totientSum entry.1 < entry.2+1 ∧ saddleTest entry.1 r (entry.2+1) u < 1 ∧
      rateTest entry.1 r (entry.2+1) u < 1 := by
  obtain ⟨r, u, v, hv⟩ := entry_in_rows h
  have hc := List.all_eq_true.mp rows_ok _ hv
  dsimp only [rowOK] at hc
  obtain ⟨hB, he, hr, hu, hv, hs, hf, hR⟩ := of_decide_eq_true hc
  exact ⟨hB, he, r, (u : ℝ) / v, hr,
    div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv), hs, verify_parameters hr hu hv hf hR⟩

end EvenBetaCounts.SharpParameters
