module

public import EvenBetaCounts.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

namespace EvenBetaCounts

theorem countEndpoint_even (B : ℕ) : Even (countEndpoint B) := by
  simp [countEndpoint]

theorem countEndpoint_le_of_bound {B s : ℕ} (he : Even s)
    (h : (totientSum B : ℝ) * (66 + 45 * Real.log B) ≤ s) :
    countEndpoint B ≤ s := by
  obtain ⟨k, rfl⟩ := he
  have hceil : ⌈(totientSum B : ℝ) * (33 + (45 / 2) * Real.log B)⌉₊ ≤ k := by
    apply Nat.ceil_le.mpr
    push_cast at h
    linarith
  unfold countEndpoint
  omega

theorem countBound_nonneg (s : ℕ) : 0 ≤ countBound s := by
  unfold countBound
  positivity

theorem countBound_monoOn : MonotoneOn countBound (Set.Ici 3) := by
  intro s hs t ht hst
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog := Real.log_div_self_antitoneOn
    (Real.exp_one_lt_three.le.trans hs') (Real.exp_one_lt_three.le.trans ht')
    (by exact_mod_cast hst : (s : ℝ) ≤ t)
  have htpos : 0 < Real.log (t : ℝ) / (t : ℝ) :=
    div_pos (Real.log_pos (by linarith)) (by linarith)
  have hratio : (s : ℝ) / Real.log s ≤ (t : ℝ) / Real.log t := by
    simpa only [one_div_div] using one_div_le_one_div_of_le htpos hlog
  unfold countBound
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by positivity)

theorem countBound_sq {s : ℕ} (hs : 3 ≤ s) :
    countBound s ^ 2 = (2 * Real.pi ^ 2 / 135) * ((s : ℝ) / Real.log s) := by
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hpos : 0 ≤ (s : ℝ) / Real.log s :=
    div_nonneg (by positivity) (Real.log_pos (by linarith)).le
  unfold countBound
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 135),
    Real.sq_sqrt hpos]
  ring

/-- A rationally certified squared endpoint comparison bounds the real expression. -/
theorem countBound_lt_of_sq {s : ℕ} (hs : 3 ≤ s) {B : ℕ}
    (h : (2 * Real.pi ^ 2 / 135) * (s : ℝ) < (B : ℝ) ^ 2 * Real.log s) :
    countBound s < (B : ℝ) := by
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  apply (sq_lt_sq₀ (countBound_nonneg s) (by positivity)).1
  rw [countBound_sq hs, ← mul_div_assoc]
  exact (div_lt_iff₀ (Real.log_pos (by linarith))).2 h

/-- The integer lower bound transfers from a certified earlier cutoff. -/
theorem floor_countBound_le_of_interval {s t B : ℕ} (hs : 3 ≤ s) (hst : s ≤ t)
    (hcount : B ≤ irrationalCount s) (ht : countBound t < ((B + 1 : ℕ) : ℝ)) :
    ⌊countBound s⌋₊ ≤ irrationalCount s := by
  have hmono := countBound_monoOn hs (hs.trans hst) hst
  have hb := (Nat.floor_lt (countBound_nonneg s)).2 (hmono.trans_lt ht)
  exact (Nat.lt_succ_iff.mp hb).trans hcount

/-- The corresponding transfer for the unrounded inequality. -/
theorem countBound_le_of_interval {s t B : ℕ} (hs : 3 ≤ s) (hst : s ≤ t)
    (hcount : B ≤ irrationalCount s) (ht : countBound t ≤ (B : ℝ)) :
    countBound s ≤ (irrationalCount s : ℝ) :=
  (countBound_monoOn hs (hs.trans hst) hst).trans (ht.trans (by exact_mod_cast hcount))

end EvenBetaCounts
