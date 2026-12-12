module

public import FifteenBeta.CertA.Padded

@[expose] public section

namespace BetaIrr.Fifteen.CertA

theorem bounded_le (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (ha' : 0 < a.num) (hb' : 0 < b.num) (h : ℤ) (hc : bounded a b h = true)
    (x : ℚ) (hx : a.val < x) (hy : x < b.val) :
    eStar x ≤ (h:ℚ) / 16 := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hc
  have hi : a.num / a.den ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    refine le_trans ?_ hx.le
    exact (le_div_iff₀ (by positivity : (0:ℚ) < a.den)).mpr
      (by exact_mod_cast Int.ediv_mul_le a.num ha.ne')
  have hs : 16 * best x ≤ h + 221 * (a.num / a.den) := by
    rcases best_cases x with hz|⟨o,ho,hf,he⟩
    · rw [hz, mul_zero]; exact hc.1
    rcases hc.2 o ho with hf'|hu
    · have h1 := floor_up a b ha hb x hx hy o
      have h2 := floor_up a b ha hb x hx hy (diff (96,0) o)
      rw [offset_diff, show offset (96,0) x = x by unfold offset; norm_num] at h2
      unfold feasible at hf
      omega
    · have hl := upper_le a b ha hb ha' hb' x hx hy o ho
      omega
  have he : (16:ℚ) * (best x:ℚ) ≤ h + 221 * (⌊x⌋:ℚ) := by
    exact_mod_cast (show 16 * best x ≤ h + 221 * ⌊x⌋ by omega)
  unfold eStar G
  linarith

lemma cost (a b : Point)
    (ha' : 0 < a.num) (hb' : 0 < b.num) (h u : ℤ)
    (hc : h * 268435456 * (b.num * a.den - a.num * b.den) ≤ u * a.num * b.num) :
    ((h:ℝ) / 16) * (1 / (a.val : ℝ) - 1 / (b.val : ℝ)) ≤ (u:ℝ) / 4294967296 := by
  have he : (h:ℝ) * 268435456 * ((b.num:ℝ) * a.den - a.num * (b.den:ℝ)) ≤
      (u:ℝ) * a.num * b.num := by exact_mod_cast hc
  unfold Point.val
  push_cast
  rw [one_div,one_div,inv_div,inv_div]
  field_simp
  linarith

end BetaIrr.Fifteen.CertA
