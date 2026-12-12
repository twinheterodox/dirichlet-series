module

public import AsymptoticBeta.Grid

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset Real Filter
open scoped Topology

/-- The product of the two numerator normalization factors on one denominator. -/
def charge (q : ℕ) : ℕ :=
  q ^ q.totient * ∏ p ∈ q.primeFactors, p ^ (q.totient / (p - 1))

def normalizingFactor (Q : Finset ℕ) := ∏ q ∈ Q, charge q

theorem charge_pos {q : ℕ} (hq : 0 < q) : 0 < charge q :=
  Nat.mul_pos (pow_pos hq _) (prod_pos fun _ hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _)

def surcharge (p : ℕ) : ℝ := log (p:ℝ) / ((p:ℝ) - 1)

theorem log_charge {q : ℕ} (hq : 0 < q) :
    log (charge q) = q.totient * (log q + ∑ p ∈ q.primeFactors, surcharge p) := by
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast Nat.pos_of_mem_primeFactors h
  unfold charge
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, log_mul (by positivity)
    (prod_pos fun p h ↦ by rw [Nat.cast_pow]; exact pow_pos (hp p h) _).ne',
    log_pow, log_prod (fun p h ↦ by rw [Nat.cast_pow]; exact (pow_pos (hp p h) _).ne'),
    mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p h
  have ht := Nat.prime_of_mem_primeFactors h
  have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.totient_prime ht] at hd
  rw [Nat.cast_pow, log_pow, Nat.cast_div hd
    (by exact_mod_cast (show p - 1 ≠ 0 by have := ht.one_lt; omega)),
    Nat.cast_sub ht.one_lt.le, Nat.cast_one, surcharge]
  ring

theorem log_factors_le {q : ℕ} (hq : 0 < q) :
    ∑ p ∈ q.primeFactors, log (p:ℝ) ≤ log q := by
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast Nat.pos_of_mem_primeFactors h
  rw [← log_prod (fun p h ↦ (hp p h).ne')]
  apply log_le_log (prod_pos hp)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

/-- Splitting at a fixed threshold gives a uniform o(log q) estimate. -/
theorem surcharge_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q →
      ∑ p ∈ q.primeFactors, surcharge p ≤ C + δ * log q := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ + 1)
  let f (p : ℕ) := |surcharge p|
  refine ⟨∑ p ∈ range N, f p, sum_nonneg (fun p _ ↦ abs_nonneg _), ?_⟩
  intro q hq
  calc
    _ ≤ ∑ p ∈ q.primeFactors, ((if p < N then f p else 0) + δ * log p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have ht : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hl := log_nonneg ht.le
      split_ifs with h
      · exact (le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg hδ.le hl))
      · have hc : 1 / δ < (p:ℝ) - 1 := by
          linarith [show (N:ℝ) ≤ p by exact_mod_cast le_of_not_gt h]
        rw [zero_add, surcharge, div_le_iff₀ (by linarith : 0 < (p:ℝ) - 1)]
        have hm := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hc).le hl
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (log_factors_le hq) hδ.le)
      exact sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2) (fun p _ _ ↦ abs_nonneg _)

theorem grid_height (P : Finset Nat.Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 ≤ B → ∀ q ∈ grids P B, (q:ℝ) ≤ c * B := by
  let c := ∑ n ∈ Icc 1 (period P), boost P n
  have hc (n) (hn : n ∈ Icc 1 (period P)) : boost P n ≤ c :=
    single_le_sum (f := boost P) (fun n _ ↦ (boost_pos P n).le) hn
  have hc' := (boost_pos P 1).trans_le (hc 1 (mem_Icc.mpr ⟨le_rfl,period_pos P⟩))
  refine ⟨2*c, by positivity, ?_⟩
  intro B hB q hq
  obtain ⟨⟨n,k⟩,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hn,hk⟩ := mem_addresses.mp hx
  have h₁ : (n:ℝ) ≤ period P := by exact_mod_cast hn.2
  have h₂ : (k:ℝ) + 1 ≤ steps P B n := by exact_mod_cast hk
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ 2 * period P by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (hc n (mem_Icc.mpr hn)) hB
  simp only [denominator, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linarith [steps_bound P hB n]

end AsymptoticBeta
