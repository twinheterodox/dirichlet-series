module

/- Adapted for the fifteen-value parameters from telaviv/beta-irrationality v1.0
   (Apache-2.0). See the attribution and license in krisman-beta/lean. -/
public import UniformBeta.Extra

@[expose] public section

namespace UniformBeta
open FifteenBeta (NN_lt_pow_log odd_natAbs_lt aPow a_bound_small_pow a_bound_two_pow)

open Finset BetaIrr BetaIrr.Fifteen BetaIrr.Arith BetaIrr.Fifteen.Arith
open BetaIrr.PFData (Bq)
open BetaIrr.I3.Arith (vge_ind_int vge_two' padicValRat_int_le_ind vge_div_two_two
  padicValRat_int_le cast_odd vge_two_pow padicValRat_two_two)

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def loss (m q r p : ℕ) : ℤ :=
  if p ≤ nOf m then ((2*r-2*q : ℕ):ℤ) * Nat.log p (NN m) else 0

theorem loss_nonneg (m q r p : ℕ) : 0 ≤ loss m q r p := by
  unfold loss
  split <;> positivity

theorem loss_ge (m q r p : ℕ) [hp : Fact p.Prime] (hle : p ≤ nOf m) :
    ((2*r-2*q : ℕ) : ℤ) ≤ loss m q r p := by
  have h1 : 1 ≤ Nat.log p (NN m) :=
    Nat.le_log_of_pow_le hp.out.one_lt (by simpa using hle.trans (nOf_lt_NN m).le)
  rw [loss,ite_eq_left hle]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h1)

theorem cost_paid (m q r p : ℕ) [hp : Fact p.Prime] :
    vge p (loss m q r p) ((extra m:ℚ)^(2*r-2*q)) := by
  rw [loss]
  split
  · next h => exact vge_pow (extra_covers m p h) _
  · exact_mod_cast vge_nat (p := p) (extra m ^ (2*r-2*q))

theorem bounds_small_pow (m q r : ℕ) (hr : q ≤ r) (hpn : p ≤ nOf m) (hp2 : p ≠ 2) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p (-(q:ℤ)*Esmall m p - loss m q r p) (aPow m q i k * 2 ^ (i + 2*r)) ∧
      vge p (-(q:ℤ)*Esmall m p - loss m q r p) (aPow m q i k * 2 ^ (i + 2*r) * Bq (i + 2*r) k) := by
  have hlog := NN_lt_pow_log (p := p) m
  set lam : ℤ := (Nat.log p (NN m) : ℤ) with hlam
  have hA := a_bound_small_pow m q hp2 i k hk
  have hE : -nuSmall m p k ≤ (range (nOf m + 1)).sup' nonempty_range_add_one
      (fun k => -nuSmall m p k) :=
    le_sup' (fun k => -nuSmall m p k) (mem_range.mpr (by omega))
  have hB := vge_Bq (p := p) (i + 2*r) k lam (fun m' hm' => by
    rw [cast_odd]
    have hlt : ((2 * m' + 1 : ℕ) : ℤ).natAbs < p ^ (Nat.log p (NN m) + 1) := by
      have := odd_natAbs_lt m m' k hk hm'; omega
    exact_mod_cast padicValRat_int_le (by omega) hlt)
  have h2 := vge_two_pow (p := p) (i + 2*r)
  have hl0 : 0 ≤ lam := by positivity
  have hBk : (Bk m k : ℤ) ≤ 31 := by exact_mod_cast Bk_le m k
  have hi : (0 : ℤ) ≤ i := by positivity
  unfold Esmall
  rw [loss, ite_eq_left hpn, Nat.cast_sub (by omega : 2*q ≤ 2*r)]
  push_cast at hB ⊢
  have hqr : (q:ℤ) ≤ r := by exact_mod_cast hr
  have hqr' := mul_le_mul_of_nonneg_right hqr hl0
  subst lam
  refine ⟨vge_mono (vge_mul hA h2) ?_, vge_mono (vge_mul (vge_mul hA h2) hB) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]
  · nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]

theorem bounds_two_pow (m q r i k : ℕ) (hr : q ≤ r) (hk : k ≤ nOf m) :
    vge 2 (-(q:ℤ)*E2 m) (aPow m q i k * 2 ^ (i + 2*r)) ∧
      vge 2 (-(q:ℤ)*E2 m) (aPow m q i k * 2 ^ (i + 2*r) * Bq (i + 2*r) k) := by
  set lam : ℤ := (Nat.log 2 (nOf m) : ℤ) with hlam
  have hA := a_bound_two_pow m q i k hk
  have hE : -nu2 m k ≤ (range (nOf m + 1)).sup' nonempty_range_add_one (fun k => -nu2 m k) :=
    le_sup' (fun k => -nu2 m k) (mem_range.mpr (by omega))
  have hB := vge_Bq (p := 2) (i + 2*r) k 0 (fun m' _ => by
    rw [cast_odd, padicValRat_int_eq_zero (by push_cast; omega)])
  have h2 : vge 2 ((i + 2*r : ℕ) * 1) ((2 : ℚ) ^ (i + 2*r)) := by
    have := vge_pow (vge_self (p := 2) (x := 2)) (i + 2*r)
    rwa [padicValRat_two_two] at this
  have hl0 : 0 ≤ lam := by positivity
  have hBk : (Bk m k : ℤ) ≤ 31 := by exact_mod_cast Bk_le m k
  have hi : (0 : ℤ) ≤ i := by positivity
  have hqr : (q:ℤ) ≤ r := by exact_mod_cast hr
  unfold E2
  refine ⟨vge_mono (vge_mul hA h2) ?_, vge_mono (vge_mul (vge_mul hA h2) hB) ?_⟩
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]

end
end UniformBeta
