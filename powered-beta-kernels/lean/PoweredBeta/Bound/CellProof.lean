module

public import PoweredBeta.Bound.Padded

@[expose] public section

namespace BetaIrr.I3.Bound

theorem bounded_le (a b : Point) (ha : 0 < a.den) (hb : 0 < b.den)
    (ha' : 0 < a.num) (hb' : 0 < b.num) (h : ℤ) (hc : bounded a b h = true)
    (x : ℚ) (hx : a.val < x) (hy : x < b.val) :
    eStar x ≤ (h:ℚ) / 10 := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hi : a.num / a.den ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    refine le_trans ?_ hx.le
    exact (le_div_iff₀ (by positivity : (0:ℚ) < a.den)).mpr
      (by exact_mod_cast Int.ediv_mul_le a.num ha.ne')
  have hs : 10 * best x ≤ h + 179 * (a.num / a.den) := by
    rcases best_cases x with hz|⟨o,ho,he⟩
    · rw [hz, mul_zero]; exact hc.1
    have hu := hc.2 o ho
    have hl := upper_le a b ha hb ha' hb' x hx hy o ho
    omega
  have he : (10:ℚ) * (best x:ℚ) ≤ h + 179 * (⌊x⌋:ℚ) := by
    exact_mod_cast (show 10 * best x ≤ h + 179 * ⌊x⌋ by omega)
  unfold eStar G
  linarith

lemma cost (a b : Point)
    (ha' : 0 < a.num) (hb' : 0 < b.num) (h u : ℤ)
    (hc : h * 68719476736 * (b.num * a.den - a.num * b.den) ≤ 10 * u * a.num * b.num) :
    ((h:ℝ) / 10) * (1 / (a.val : ℝ) - 1 / (b.val : ℝ)) ≤ (u:ℝ) / 68719476736 := by
  have he : (h:ℝ) * 68719476736 * ((b.num:ℝ) * a.den - a.num * (b.den:ℝ)) ≤
      10 * (u:ℝ) * a.num * b.num := by exact_mod_cast hc
  unfold Point.val
  push_cast
  rw [one_div,one_div,inv_div,inv_div]
  field_simp
  linarith

end BetaIrr.I3.Bound
