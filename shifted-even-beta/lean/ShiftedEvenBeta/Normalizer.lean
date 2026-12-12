module

public import ShiftedEvenBeta.Rate
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

namespace ShiftedEvenBeta

/-- At r = 2 the length parameter L is 5 and the exponent of p
in the extra product is the ceiling of 5 / (p − 1). -/
def gridFactor (d : ℕ) : ℕ :=
  (2*d)^5 * ∏ p ∈ d.primeFactors, p ^ ((5 + (p - 2)) / (p - 1))

def normalizer (B : ℕ) : ℕ :=
  ∏ d ∈ (Finset.Icc 1 (2 * B - 1)).filter Odd, gridFactor d ^ Nat.totient d

theorem normalizer_pos (B : ℕ) : 0 < normalizer B := by
  apply Finset.prod_pos
  intro d hd
  have h : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  apply pow_pos
  apply Nat.mul_pos (by positivity)
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem gridFactor_le {d : ℕ} (hd : Odd d) : gridFactor d ≤ 2^5 * d^8 := by
  have h : ∏ p ∈ d.primeFactors, p ^ ((5 + (p - 2)) / (p - 1)) ≤ d^3 := by
    calc
      _ ≤ ∏ p ∈ d.primeFactors, p^3 := by
        apply Finset.prod_le_prod
        intro p hp
        have hp₂ := (Nat.prime_of_mem_primeFactors hp).two_le
        have hp₃ : 3 ≤ p := by
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have ho := Nat.odd_iff.mp hd
          by_contra! he
          have htwo : p = 2 := by omega
          rw [htwo] at hpd
          omega
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.div_le_iff_le_mul (by omega)]
        omega
      _ ≤ d^3 := by
        rw [Finset.prod_pow]
        exact Nat.pow_le_pow_left (Nat.le_of_dvd hd.pos (Nat.prod_primeFactors_dvd d)) _
  unfold gridFactor
  apply (Nat.mul_le_mul_left _ h).trans
  exact le_of_eq (by ring)

theorem normalizer_le (B : ℕ) :
    normalizer B ≤ 2 ^ (5 * oddTotientSum B) * (2*B-1) ^ (8 * oddTotientSum B) := by
  let M := 2*B-1
  let J := (Finset.Icc 1 M).filter Odd
  calc
    normalizer B ≤ ∏ d ∈ J, (2^5 * M^8) ^ Nat.totient d := by
      apply Finset.prod_le_prod
      intro d hd
      obtain ⟨hi, ho⟩ := Finset.mem_filter.mp hd
      apply Nat.pow_le_pow_left
      exact (gridFactor_le ho).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Finset.mem_Icc.mp hi).2 _))
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul, ← pow_mul]
      rfl

theorem uniform_rate_lt_one {m B : ℕ} (hm : Odd m) (hB : 0 < B) :
    rate m B (uniformOrder m B) (normalizer B) (68/25) (1/100) < 1 := by
  apply uniform_rate hm hB (Nat.cast_pos.mpr (normalizer_pos B))
  exact_mod_cast normalizer_le B

end ShiftedEvenBeta
