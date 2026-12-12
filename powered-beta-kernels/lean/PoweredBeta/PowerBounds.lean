module

/- Adapted from telaviv/beta-irrationality v1.0, I3/Arith (Apache-2.0).
   Extend the coefficient bounds from the local kernel to arbitrary positive powers. -/
public import BetaIrrational.I3.Arith.Integrality

@[expose] public section

namespace PoweredBeta

open Finset BetaIrr BetaIrr.I3 BetaIrr.Arith BetaIrr.I3.Arith
open BetaIrr.PFData (Bq)

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

/-- Principal-part coefficient of the qth power in the original t coordinate. -/
def aPow (m q i k : ℕ) : ℚ :=
  if 1 ≤ i ∧ i ≤ q * Bk m k then
    PowerSeries.coeff (q * Bk m k - i) (fSeries m k ^ q)
  else 0

theorem vge_aPow (m q i k : ℕ) (lam eE : ℤ) (eZ : ℤ → ℤ) (eP : ℕ → ℤ)
    (hE1 : vge p eE ((nOf m : ℚ) - 2 * k)) (hE2 : vge p (eE - lam) 2)
    (hZ : ∀ l ∈ zeroSet m, vge p (eZ l) (-(k : ℚ) - 1 / 2 - l) ∧ eZ l ≤ lam)
    (hP : ∀ k' ≤ nOf m, k' ≠ k →
      eP k' ≤ -padicValRat p ((k' : ℚ) - k) ∧ padicValRat p ((k' : ℚ) - k) ≤ lam) :
    vge p (q * etot m k eE eZ eP - lam * ((q:ℤ) * Bk m k - i)) (aPow m q i k) := by
  unfold aPow
  split_ifs with hi
  · have h := psge_pow (psge_fSeries m k lam eE eZ eP hE1 hE2 hZ hP) q (q * Bk m k - i)
    rw [Nat.cast_sub hi.2, Nat.cast_mul] at h
    exact h
  · exact vge_zero _

theorem a_bound_sharp_pow (m q : ℕ) (hp2 : p ≠ 2) (hN : NN m < p ^ 2) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p (q * eSharp m p k - ((q:ℤ) * Bk m k - i)) (aPow m q i k) := by
  have h := vge_aPow (p := p) m q i k 1 (if (p : ℤ) ∣ (nOf m : ℤ) - 2 * k then 1 else 0)
    (fun l => if (p : ℤ) ∣ wl k l then 1 else 0)
    (fun k' => -(if (p : ℤ) ∣ (k' : ℤ) - k then 1 else 0))
    (by rw [e_cast]; exact vge_ind_int _)
    (vge_mono vge_two' (by split_ifs <;> norm_num))
    (fun l _ => ⟨by rw [u_eq]; exact vge_div_two hp2 (vge_neg (vge_ind_int _)),
      by split_ifs <;> norm_num⟩)
    (fun k' hk' hne => by
      have hd0 : ((k' : ℤ) - k) ≠ 0 := by omega
      have hlt : ((k' : ℤ) - k).natAbs < p ^ 2 := by
        have := d_natAbs_le m k k' hk hk'; have := nOf_lt_NN m; omega
      have h1 := padicValRat_int_le_ind (p := p) hd0 hlt
      rw [d_cast]
      refine ⟨by linarith, h1.trans (by split_ifs <;> norm_num)⟩)
  rw [one_mul] at h
  exact h

theorem bounds_sharp_pow (m q : ℕ) (hp2 : p ≠ 2) (hN : NN m < p ^ 2) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p (-(q:ℤ)*Esharp m p) (aPow m q i k * 2 ^ (i + 2*q)) ∧
      vge p (-(q:ℤ)*Esharp m p) (aPow m q i k * 2 ^ (i + 2*q) * Bq (i + 2*q) k) := by
  have hA := a_bound_sharp_pow m q hp2 hN i k hk
  have hE : (Bk m k : ℤ) + 2 - eSharp m p k ≤ Esharp m p :=
    le_sup' (fun k => (Bk m k : ℤ) + 2 - eSharp m p k) (mem_range.mpr (by omega))
  have hB := vge_Bq (p := p) (i + 2*q) k 1 (fun m' hm' => by
    rw [cast_odd]
    have hlt : ((2 * m' + 1 : ℕ) : ℤ).natAbs < p ^ (1 + 1) := by
      have := odd_natAbs_lt m m' k hk hm'; rw [show 1 + 1 = 2 from rfl]; omega
    exact_mod_cast padicValRat_int_le (by omega) hlt)
  have h2 := vge_two_pow (p := p) (i + 2*q)
  refine ⟨vge_mono (vge_mul hA h2) ?_, vge_mono (vge_mul (vge_mul hA h2) hB) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q)]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q)]

theorem a_bound_small_pow (m q : ℕ) (hp2 : p ≠ 2) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p (q * nuSmall m p k - (Nat.log p (NN m) : ℤ) * ((q:ℤ) * Bk m k - i)) (aPow m q i k) := by
  have hlog := NN_lt_pow_log (p := p) m
  have h := vge_aPow (p := p) m q i k (Nat.log p (NN m) : ℤ) 0
    (fun l => (padicValInt p (wl k l) : ℤ))
    (fun k' => -(padicValInt p ((k' : ℤ) - k) : ℤ))
    (by rw [e_cast]; exact vge_int _)
    (vge_mono vge_two' (by omega))
    (fun l hl => by
      refine ⟨?_, ?_⟩
      · rw [u_eq]
        refine vge_div_two hp2 (vge_neg ?_)
        intro _; rw [padicValRat.of_int]
      · have := padicValRat_int_le (p := p) (wl_ne_zero k l)
          (e := Nat.log p (NN m)) ((wl_natAbs_lt m k hk l hl).trans hlog)
        rw [padicValRat.of_int] at this
        exact this)
    (fun k' hk' hne => by
      have hd0 : ((k' : ℤ) - k) ≠ 0 := by omega
      have hlt : ((k' : ℤ) - k).natAbs < p ^ (Nat.log p (NN m) + 1) := by
        have := d_natAbs_le m k k' hk hk'; have := nOf_lt_NN m; omega
      have h1 := padicValRat_int_le (p := p) hd0 hlt
      rw [d_cast]
      refine ⟨?_, h1⟩
      rw [padicValRat.of_int])
  exact h

theorem bounds_small_pow (m q : ℕ) (hp2 : p ≠ 2) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p (-(q:ℤ)*Esmall m p) (aPow m q i k * 2 ^ (i + 2*q)) ∧
      vge p (-(q:ℤ)*Esmall m p) (aPow m q i k * 2 ^ (i + 2*q) * Bq (i + 2*q) k) := by
  have hlog := NN_lt_pow_log (p := p) m
  set lam : ℤ := (Nat.log p (NN m) : ℤ) with hlam
  have hA := a_bound_small_pow m q hp2 i k hk
  have hE : -nuSmall m p k ≤ (range (nOf m + 1)).sup' nonempty_range_add_one
      (fun k => -nuSmall m p k) :=
    le_sup' (fun k => -nuSmall m p k) (mem_range.mpr (by omega))
  have hB := vge_Bq (p := p) (i + 2*q) k lam (fun m' hm' => by
    rw [cast_odd]
    have hlt : ((2 * m' + 1 : ℕ) : ℤ).natAbs < p ^ (Nat.log p (NN m) + 1) := by
      have := odd_natAbs_lt m m' k hk hm'; omega
    exact_mod_cast padicValRat_int_le (by omega) hlt)
  have h2 := vge_two_pow (p := p) (i + 2*q)
  have hl0 : 0 ≤ lam := by positivity
  have hBk : (Bk m k : ℤ) ≤ 35 := by exact_mod_cast Bk_le m k
  have hi : (0 : ℤ) ≤ i := by positivity
  unfold Esmall
  refine ⟨vge_mono (vge_mul hA h2) ?_, vge_mono (vge_mul (vge_mul hA h2) hB) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]

theorem a_bound_two_pow (m q i k : ℕ) (hk : k ≤ nOf m) :
    vge 2 (q * nu2 m k - (Nat.log 2 (nOf m) : ℤ) * ((q:ℤ) * Bk m k - i)) (aPow m q i k) := by
  have hlog : nOf m < 2 ^ (Nat.log 2 (nOf m) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h := vge_aPow (p := 2) m q i k (Nat.log 2 (nOf m) : ℤ) 1
    (fun _ => -1)
    (fun k' => -(padicValInt 2 ((k' : ℤ) - k) : ℤ))
    (by
      rw [e_cast]
      refine vge_int_dvd ?_
      unfold nOf; push_cast; omega)
    (by
      refine vge_mono (vge_self (p := 2) (x := 2)) ?_
      rw [padicValRat_two_two]; omega)
    (fun l _ => by
      refine ⟨?_, by omega⟩
      rw [u_eq]
      simpa using vge_div_two_two (vge_neg (vge_int (p := 2) (wl k l))))
    (fun k' hk' hne => by
      have hd0 : ((k' : ℤ) - k) ≠ 0 := by omega
      have hlt : ((k' : ℤ) - k).natAbs < 2 ^ (Nat.log 2 (nOf m) + 1) := by
        have := d_natAbs_le m k k' hk hk'; omega
      have h1 := padicValRat_int_le (p := 2) hd0 hlt
      rw [d_cast]
      refine ⟨?_, h1⟩
      rw [padicValRat.of_int])
  exact h

theorem bounds_two_pow (m q i k : ℕ) (hk : k ≤ nOf m) :
    vge 2 (-(q:ℤ)*E2 m) (aPow m q i k * 2 ^ (i + 2*q)) ∧
      vge 2 (-(q:ℤ)*E2 m) (aPow m q i k * 2 ^ (i + 2*q) * Bq (i + 2*q) k) := by
  set lam : ℤ := (Nat.log 2 (nOf m) : ℤ) with hlam
  have hA := a_bound_two_pow m q i k hk
  have hE : -nu2 m k ≤ (range (nOf m + 1)).sup' nonempty_range_add_one (fun k => -nu2 m k) :=
    le_sup' (fun k => -nu2 m k) (mem_range.mpr (by omega))
  have hB := vge_Bq (p := 2) (i + 2*q) k 0 (fun m' _ => by
    rw [cast_odd, padicValRat_int_eq_zero (by push_cast; omega)])
  have h2 : vge 2 ((i + 2*q : ℕ) * 1) ((2 : ℚ) ^ (i + 2*q)) := by
    have := vge_pow (vge_self (p := 2) (x := 2)) (i + 2*q)
    rwa [padicValRat_two_two] at this
  have hl0 : 0 ≤ lam := by positivity
  have hBk : (Bk m k : ℤ) ≤ 35 := by exact_mod_cast Bk_le m k
  have hi : (0 : ℤ) ≤ i := by positivity
  unfold E2
  refine ⟨vge_mono (vge_mul hA h2) ?_, vge_mono (vge_mul (vge_mul hA h2) hB) ?_⟩
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left hE (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_left hBk (mul_nonneg hl0 (Int.natCast_nonneg q))]

theorem a_int_pow (m q : ℕ) (hp2 : p ≠ 2) (hpn : nOf m < p) (i k : ℕ) (hk : k ≤ nOf m) :
    vge p 0 (aPow m q i k) := by
  have h := vge_aPow (p := p) m q i k 0 0 (fun _ => 0) (fun _ => 0)
    (by rw [e_cast]; exact vge_int _)
    (by simpa using vge_two' (p := p))
    (fun l _ => ⟨by rw [u_eq]; exact vge_div_two hp2 (vge_neg (vge_int _)), le_rfl⟩)
    (fun k' hk' hne => by
      have hd0 : ((k' : ℤ) - k) ≠ 0 := by omega
      have hnd : ¬ (p : ℤ) ∣ ((k' : ℤ) - k) := by
        intro hd
        have h1 : p ∣ ((k' : ℤ) - k).natAbs := Int.natCast_dvd.mp hd
        have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) h1
        have := d_natAbs_le m k k' hk hk'
        omega
      rw [d_cast, padicValRat_int_eq_zero hnd]
      simp)
  have he : etot m k 0 (fun _ => 0) (fun _ => 0) = 0 := by simp [etot]
  rw [he, mul_zero, zero_mul, sub_zero] at h
  exact h

end
end PoweredBeta
