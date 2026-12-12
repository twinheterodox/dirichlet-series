module

public import Mathlib.NumberTheory.Chebyshev
public import BetaCommon.PrimeSeparation

@[expose] public section

namespace BetaCommon

/-- A rational number integral at every prime has denominator one. -/
theorem exists_int_of_all_padic_norm_le_one (q : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖(q : ℚ_[p])‖ ≤ 1) : ∃ z : ℤ, (z : ℚ) = q := by
  refine ⟨q.num, (Rat.den_eq_one_iff q).mp ?_⟩
  by_contra hden
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hden
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : p.Coprime q.num.natAbs := q.reduced.symm.of_dvd_left hd
  have hn : ‖(q.num : ℚ_[p])‖ = 1 := by
    apply Padic.norm_intCast_eq_one_iff.mpr
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact hc.symm
  have hd' := (Padic.norm_natCast_lt_one_iff (p := p)).mpr hd
  have hpos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_pos.ne')
  have hle := h p
  rw [Rat.cast_def, norm_div, hn, div_le_iff₀ hpos, one_mul] at hle
  exact (not_lt_of_ge hle) hd'

private theorem padic_norm_sum_le_one {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))))

private theorem int_dvd_delta_of_poles (step : ℕ) {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) (hne : k ≠ h) :
    step * ((k : ℤ) - (h : ℤ)) ∣ ((step * Nat.lcmUpto n : ℕ) : ℤ) := by
  have hdvd (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) : (a : ℤ) ∣ (Nat.lcmUpto n : ℤ) := by
    exact Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha, han⟩))
  rw [Nat.cast_mul]
  apply mul_dvd_mul_left
  rcases lt_or_gt_of_ne hne with hkh | hhk
  · have he : (k : ℤ) - (h : ℤ) = -((h - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkh.le]; ring
    rw [he, neg_dvd]
    exact hdvd _ (by omega) (by omega)
  · rw [← Nat.cast_sub hhk.le]
    exact hdvd _ (by omega) (by omega)

/-- Grouping at equally spaced poles. The bound is on the whole sum over pole orders,
not on the individual terms at a pole with a large valuation. -/
theorem grouped_pole_integral {ι : Type*} (step : ℕ) {n h S : ℕ} (hh : h ≤ n)
    (J : Finset ι) (e : ι → ℕ) (hS : ∀ i ∈ J, e i ≤ S)
    (x : ℚ) (a : ℕ → ι → ℚ)
    (hcoeff : ∀ k ≤ n, ∀ i ∈ J,
      ∃ z : ℤ, (z : ℚ) = (step * Nat.lcmUpto n : ℚ) ^ (S - e i) * a k i)
    (hzero : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ J,
      a k i / (x + step * ((k : ℚ) - (h : ℚ))) ^ e i = 0) :
    ∃ z : ℤ, (z : ℚ) = (step * Nat.lcmUpto n : ℚ) ^ S *
      ∑ i ∈ J, a h i / x ^ e i := by
  classical
  apply exists_int_of_all_padic_norm_le_one
  intro p hp
  let d : ℚ_[p] := step * (Nat.lcmUpto n : ℚ_[p])
  let y (k : ℕ) : ℚ_[p] := (x : ℚ_[p]) + step * ((k : ℚ_[p]) - (h : ℚ_[p]))
  let F (k : ℕ) : ℚ_[p] := d ^ S * ∑ i ∈ J, (a k i : ℚ_[p]) / y k ^ e i
  have hy : y h = x := by simp [y]
  have hf (k : ℕ) (hk : k ≤ n) (hle : ‖d‖ ≤ ‖y k‖) : ‖F k‖ ≤ 1 := by
    dsimp only [F]
    rw [Finset.mul_sum]
    apply padic_norm_sum_le_one
    intro i hi
    have hiS := hS i hi
    obtain ⟨z, hz⟩ := hcoeff k hk i hi
    have hz' : (z : ℚ_[p]) = d ^ (S - e i) * (a k i : ℚ_[p]) := by
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, d]
        using congrArg (fun t : ℚ ↦ (t : ℚ_[p])) hz
    have he : d ^ S * ((a k i : ℚ_[p]) / y k ^ e i) = (z : ℚ_[p]) * (d / y k) ^ e i := by
      rw [hz', div_pow, ← mul_div_assoc, ← mul_div_assoc]
      rw [show d ^ (S - e i) * (a k i : ℚ_[p]) * d ^ e i = d ^ S * (a k i : ℚ_[p]) by
        rw [mul_right_comm, ← pow_add, show S - e i + e i = S by omega]]
    rw [he, norm_mul, norm_pow, norm_div]
    have hh₁ : ‖d‖ / ‖y k‖ ≤ 1 := div_le_one_of_le₀ hle (norm_nonneg _)
    apply (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z)).trans
    exact pow_le_one₀ (by positivity) hh₁
  have hsum : ∑ k ∈ Finset.range (n + 1), F k = 0 := by
    have hc := congrArg (fun t : ℚ ↦ d ^ S * (t : ℚ_[p])) hzero
    simpa only [F, y, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_natCast, Rat.cast_zero, mul_zero, Finset.mul_sum] using hc
  have ht : ‖F h‖ ≤ 1 := by
    by_cases hle : ‖d‖ ≤ ‖y h‖
    · exact hf h hh hle
    have hsmall := lt_of_not_ge hle
    have hmem : h ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hh)
    have hh' := Finset.sum_erase_add (Finset.range (n + 1)) F hmem
    rw [hsum] at hh'
    rw [← neg_eq_of_add_eq_zero_right hh', norm_neg]
    apply padic_norm_sum_le_one
    intro k hk
    have ⟨hne, hkn⟩ := Finset.mem_erase.mp hk
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkn)
    apply hf k hk'
    by_contra hle'
    have hdiff : ‖y k - y h‖ < ‖d‖ := by
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans_lt (max_lt (lt_of_not_ge hle') (by rwa [norm_neg]))
    obtain ⟨z, hz⟩ := int_dvd_delta_of_poles step hh hk' hne
    have hd' : d = (y k - y h) * (z : ℚ_[p]) := by
      have hc := congrArg (fun t : ℤ ↦ (t : ℚ_[p])) hz
      push_cast at hc
      dsimp only [d, y]
      linear_combination hc
    have hdle : ‖d‖ ≤ ‖y k - y h‖ := by
      nth_rw 1 [hd']
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
    exact (not_lt_of_ge hdle) hdiff
  simpa only [F, hy, d, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_sum, Rat.cast_div] using ht



open Finset

theorem integral_mul_sum {ι : Type*} (t : Finset ι) (d : ℚ) (f : ι → ℚ)
    (hf : ∀ i ∈ t, ∃ z : ℤ, (z : ℚ) = d * f i) :
    ∃ z : ℤ, (z : ℚ) = d * ∑ i ∈ t, f i := by
  classical
  let g (i : ι) : ℤ := if h : i ∈ t then (hf i h).choose else 0
  refine ⟨∑ i ∈ t, g i, ?_⟩
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show g i = (hf i hi).choose from dite_eq_left hi]
  exact (hf i hi).choose_spec

end BetaCommon
