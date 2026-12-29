module
public import Counts.BadRow
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real

private theorem witness_bound {X j u q p : ℕ} (s : Finset ℕ) (hp : p.Prime) :
    mass s (witnessPrime X j u q p) * log X ≤ 4 * log p := by
  by_cases h : ∃ n ∈ s, witnessPrime X j u q p n
  · obtain ⟨n, _, hn⟩ := h
    have eq : mass s (witnessPrime X j u q p) = 1 := by
      have he : {m ∈ s | witnessPrime X j u q p m} = {n} := by
        have hne := hn.1
        ext m
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, he, _⟩
          omega
        · rintro rfl
          exact ⟨by assumption, hn⟩
      simp [mass, he]
    rw [eq, one_mul]
    exact hn.2
  · have hzero : {m ∈ s | witnessPrime X j u q p m} = ∅ := by
      simp only [filter_eq_empty_iff]
      simpa only [not_exists, not_and] using h
    simpa [mass, hzero] using (Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p))

private theorem via_bound {X j u q : ℕ} (s : Finset ℕ) (hx : 0 < X)
    (hu : 0 < u) (hq : 0 < q) :
    mass s (viaPrime X j u q) * log X ≤ 12 * log 4 * X * (u:ℝ)⁻¹ * (q:ℝ)⁻¹ := by
  let r := 3*X / (u*q)
  have hlog : 0 ≤ log X := Real.log_nonneg (by exact_mod_cast hx)
  have hsum : mass s (viaPrime X j u q) ≤ ∑ p ∈ Nat.primesLE r,
      mass s (witnessPrime X j u q p) :=
    mass_cover (witnessPrime X j u q) (fun _ _ h ↦ h)
  have hr : (r:ℝ) ≤ 3*X / ((u:ℝ)*q) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (3*X) (u*q)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hlog
    _ ≤ 4 * Chebyshev.theta r := by
      rw [sum_mul, Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
      exact sum_le_sum fun p hp ↦ witness_bound _ (Nat.mem_primesLE.mp hp).2
    _ ≤ 4 * (log 4 * (3*X / ((u:ℝ)*q))) := by
      have hh := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) r)
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hr
        (Real.log_nonneg (by norm_num)))) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

theorem exception_bound {X W : ℕ} (hx : 0 < X) (hw : W ≤ X) (hw' : (W^2)^2 ≤ X) :
    mass (Ioc X (2*X)) (fun n ↦ ¬good W n) * log X ≤
      ((W:ℝ)+1) * (12 * log 4 * X * weight (Icc 1 (W^2)) * weight (singles (3*X))) := by
  let s := Ioc X (2*X)
  let R := fun j u n ↦ ∃ q ∈ singles (3*X), viaPrime X j u q n
  let P := fun j n ↦ ∃ u ∈ Icc 1 (W^2), R j u n
  have hlog : 0 ≤ log X := Real.log_nonneg (by exact_mod_cast hx)
  have sub : mass s (fun n ↦ ¬good W n) ≤ ∑ j ∈ range (W+1), mass s (P j) :=
    mass_cover P fun _ hn h ↦ bad_rep hx hw hw' hn h
  apply (mul_le_mul_of_nonneg_right sub hlog).trans
  rw [sum_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← card_range (W+1),
    ← nsmul_eq_mul, ← sum_const, card_range]
  refine sum_le_sum fun j _ ↦ ?_
  have sub' : mass s (P j) ≤ ∑ u ∈ Icc 1 (W^2), mass s (R j u) :=
    mass_cover (R j) fun _ _ h ↦ h
  apply (mul_le_mul_of_nonneg_right sub' hlog).trans
  rw [sum_mul, weight, mul_sum, sum_mul]
  refine sum_le_sum fun u hu ↦ ?_
  have sub'' : mass s (R j u) ≤ ∑ q ∈ singles (3*X), mass s (viaPrime X j u q) :=
    mass_cover (viaPrime X j u) fun _ _ h ↦ h
  apply (mul_le_mul_of_nonneg_right sub'' hlog).trans
  rw [sum_mul, weight, mul_sum]
  exact sum_le_sum fun q hq ↦ via_bound s hx (mem_Icc.mp hu).1 (singles_pos hq)

end Counts
