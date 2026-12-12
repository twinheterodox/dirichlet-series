module

public import AsymptoticBeta.Fractions
public import BetaCommon.IntegralSeries

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Finset BetaCommon

def extra (n q : ℕ) := ∏ p ∈ q.primeFactors, p ^ (n/(p-1))

def payment (n q : ℕ) := q^n * extra n q

theorem extra_pos (n q : ℕ) : 0 < extra n q :=
  prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem extra_covers (n q : ℕ) (p : ℕ) (hp : p ∈ q.primeFactors) :
    1 * n.factorial.factorization p ≤ (extra n q).factorization p := by
  have h := Nat.prime_of_mem_primeFactors hp
  rw [one_mul]
  apply (Nat.factorization_factorial_le_div_pred h n).trans
  exact (h.pow_dvd_iff_le_factorization (extra_pos n q).ne').mp
    (dvd_prod_of_mem (fun a : ℕ ↦ a ^ (n/(a-1))) hp)

theorem charge_covers (n q : ℕ) : payment n q ^ q.totient ∣ charge q ^ n := by
  rw [charge,payment,mul_pow,mul_pow,← pow_mul,← pow_mul, mul_comm n q.totient]
  apply mul_dvd_mul_left
  unfold extra
  rw [← prod_pow,← prod_pow]
  apply prod_dvd_prod_of_dvd
  intro p hp
  rw [← pow_mul,← pow_mul]
  apply pow_dvd_pow
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have h : p-1 ∣ q.totient := by
    rw [← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd hpd
  obtain ⟨d,hd⟩ := h
  have h' : 0 < p-1 := by have := hp.two_le; omega
  rw [hd,Nat.mul_div_cancel_left _ h',← Nat.mul_assoc,mul_comm d n]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem payments_dvd (n : ℕ) (Q : Finset ℕ) :
    ∏ t ∈ fractions Q, payment n t.den ∣ normalizingFactor Q ^ n := by
  rw [fractions,prod_biUnion (row_disjoint Q),normalizingFactor,← prod_pow]
  apply prod_dvd_prod_of_dvd
  intro q _
  have he : ∏ t ∈ row q, payment n t.den = ∏ _t ∈ row q, payment n q :=
    prod_congr rfl fun _ ht ↦ by rw [row_den ht]
  rw [he,prod_const,row_card]
  exact charge_covers n q

theorem scaled_block_integral (n q : ℕ) (hq : 0 < q) (v : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ) (↑(blockWithMultiplier n 1 q q (extra n q) v) :
      PowerSeries ℚ) := by
  intro k
  rw [Polynomial.coeff_coe]
  exact blockWithMultiplier_coeff_integral hq (extra_pos n q) (extra_covers n q) q v k

end AsymptoticBeta
