module
public import Counts.Capacity
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

def singles (x : ℕ) := insert 1 (Nat.primesLE x)
def weight (S : Finset ℕ) : ℝ := ∑ d ∈ S, (d : ℝ)⁻¹

theorem weight_nonneg (S : Finset ℕ) : 0 ≤ weight S :=
  sum_nonneg fun _ _ ↦ by positivity

theorem weight_bound (m : ℕ) : weight (Icc 1 m) ≤ 1 + Real.log m := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, weight]
    using harmonic_le_one_add_log m

theorem mem_singles {p x : ℕ} : p ∈ singles x ↔ p = 1 ∨ p ≤ x ∧ p.Prime := by
  simp [singles, Nat.mem_primesLE]

theorem singles_pos {p x : ℕ} (h : p ∈ singles x) : 0 < p :=
  (mem_singles.mp h).elim (fun e ↦ by omega) (fun a ↦ a.2.pos)

private abbrev Four := (ℕ × ℕ) × (ℕ × ℕ)
private def four (S : Finset ℕ) := (S ×ˢ S) ×ˢ (S ×ˢ S)
private def join (a : Four) := a.1.1 * a.1.2 * (a.2.1 * a.2.2)

private theorem join_range {x : ℕ} (hx : 0 < x) (t : Four) (ht : t ∈ four (singles x)) :
    join t ∈ Icc 1 (x^4) := by
  have bd : ∀ a ∈ singles x, 1 ≤ a ∧ a ≤ x := by
    intro a ha
    exact ⟨singles_pos ha, (mem_singles.mp ha).elim (fun h ↦ by omega) And.left⟩
  simp only [four, mem_product] at ht
  obtain ⟨⟨a, b⟩, c, d⟩ := ht
  apply mem_Icc.mpr
  rw [show x^4 = x*x*(x*x) by ring]
  exact ⟨Nat.mul_pos (Nat.mul_pos (bd _ a).1 (bd _ b).1) (Nat.mul_pos (bd _ c).1 (bd _ d).1),
    Nat.mul_le_mul (Nat.mul_le_mul (bd _ a).2 (bd _ b).2) (Nat.mul_le_mul (bd _ c).2 (bd _ d).2)⟩

private theorem join_fiber (x n : ℕ) : #{a ∈ four (singles x) | join a = n} ≤ 625 := by
  let S : Finset Four := {a ∈ four (singles x) | join a = n}
  by_cases h : S.Nonempty
  · obtain ⟨⟨⟨a,b⟩,c,d⟩, ht⟩ := h
    have ht' := mem_filter.mp ht
    simp only [four, mem_product, join] at ht'
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩, rfl⟩ := ht'
    let U : Finset ℕ := {1,a,b,c,d}
    have hU : #U ≤ 5 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))))
    have one : ∀ p ∈ singles x, p ∣ a*b*(c*d) → p ∈ U := by
      intro p hp he
      rcases mem_singles.mp hp with e | ⟨_, hpr⟩
      · simp [U, e]
      have eq : ∀ q ∈ singles x, p ∣ q → p = q := by
        intro q hq hdv
        rcases mem_singles.mp hq with e | ⟨_, hq'⟩
        · exact (hpr.not_dvd_one (e ▸ hdv)).elim
        · exact (Nat.prime_dvd_prime_iff_eq hpr hq').mp hdv
      simp only [hpr.dvd_mul] at he
      simp only [U, mem_insert, mem_singleton]
      rcases he with (h|h)|(h|h)
      · exact .inr (.inl (eq _ ha h))
      · exact .inr (.inr (.inl (eq _ hb h)))
      · exact .inr (.inr (.inr (.inl (eq _ hc h))))
      · exact .inr (.inr (.inr (.inr (eq _ hd h))))
    have sub : {z ∈ four (singles x) | join z = a*b*(c*d)} ⊆ four U := by
      rintro ⟨⟨p,q⟩,r,s⟩
      intro hmem
      have hm := mem_filter.mp hmem
      simp only [four, mem_product, join] at hm ⊢
      obtain ⟨⟨⟨hp,hq⟩,hr,hs⟩, he⟩ := hm
      rw [← he] at one
      exact ⟨⟨one _ hp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
        one _ hq (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩,
        one _ hr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
        one _ hs (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)⟩
    apply (card_le_card sub).trans
    simp only [four, card_product]
    exact Nat.mul_le_mul (Nat.mul_le_mul hU hU) (Nat.mul_le_mul hU hU)
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).le.trans (by decide)

theorem fourth_bound {x : ℕ} (hx : 0 < x) :
    weight (singles x)^4 ≤ 625 * (1 + 4 * Real.log x) := by
  have he : weight (singles x)^4 = ∑ a ∈ four (singles x), (join a : ℝ)⁻¹ := by
    rw [show ∀ y : ℝ, y^4 = y*y*(y*y) from fun y ↦ by ring]
    simp only [four, sum_product, weight, sum_mul, mul_sum, join, Nat.cast_mul, mul_inv]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ by ring
  rw [he, ← sum_fiberwise_of_maps_to' (join_range hx) (fun n ↦ (n : ℝ)⁻¹)]
  have hb := weight_bound (x^4)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 625))
  rw [weight, mul_sum]
  refine sum_le_sum fun n _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast join_fiber x n) (by positivity)

end Counts
