module

public import GrowingPeriod.Grids

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta Finset Real

/-- Pay the main power on half a row. The prime corrections may be paid in full. -/
def halfCharge (q : ℕ) :=
  q ^ (q.totient / 2) * ∏ p ∈ q.primeFactors, p ^ (q.totient / (p - 1))

theorem halfCharge_pos {q : ℕ} (hq : 0 < q) : 0 < halfCharge q :=
  Nat.mul_pos (pow_pos hq _) (prod_pos fun _ hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _)

theorem covers (n q : ℕ) {m : ℕ} (hm : m ≤ q.totient/2) :
    payment n q ^ m ∣ halfCharge q ^ n := by
  rw [halfCharge,payment,mul_pow,mul_pow,← pow_mul,← pow_mul, mul_comm n m]
  refine mul_dvd_mul (pow_dvd_pow _ (Nat.mul_le_mul_right n hm))
    ((pow_dvd_pow _ (hm.trans (Nat.div_le_self _ _))).trans ?_)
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

theorem halfCharge_log {q : ℕ} (hq : 0 < q) :
    log (halfCharge q) ≤ (q.totient:ℝ)/2 * (log q + 2 * ∑ p ∈ q.primeFactors, surcharge p) := by
  have he : halfCharge q * q ^ q.totient = charge q * q ^ (q.totient/2) := by
    unfold halfCharge charge
    ring
  have hp := halfCharge_pos hq
  have hc := charge_pos hq
  have h := congrArg (fun m : ℕ ↦ log (m:ℝ)) he
  simp only [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity : (halfCharge q:ℝ) ≠ 0)
    (by positivity : (q:ℝ)^q.totient ≠ 0),log_mul (by positivity : (charge q:ℝ) ≠ 0)
    (by positivity : (q:ℝ)^(q.totient/2) ≠ 0), log_pow,log_charge hq] at h
  have h2 : (↑(q.totient/2:ℕ):ℝ)*2 ≤ q.totient := by exact_mod_cast Nat.div_mul_le_self q.totient 2
  have hl := log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq)
  linarith [mul_le_mul_of_nonneg_right h2 hl]

end GrowingPeriod.Selected
