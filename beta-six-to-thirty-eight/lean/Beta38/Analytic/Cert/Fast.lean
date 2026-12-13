module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Fast.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Tables

@[expose] public section

namespace Beta38.Analytic.CE

open BetaIrr.Interval BetaIrr.Interval.IV

def within : IV → IV → Bool
  | _, top => true
  | top, ival _ _ => false
  | ival a b, ival c d => decide (c ≤ a) && decide (b ≤ d)

lemma mem_of_within {I J : IV} {x : ℝ} (hx : I.mem x) (h : within I J = true) : J.mem x := by
  cases J with
  | top => trivial
  | ival c d =>
    cases I with
    | top => simp [within] at h
    | ival a b =>
      simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := hx
      exact ⟨le_trans (by exact_mod_cast h.1) h1, le_trans h2 (by exact_mod_cast h.2)⟩

def logTabChk : Bool :=
  (List.range 64).all fun j => within (logPt 60 (1 + (j : ℚ) / 64)) (logTab.getD j top)

def atanTabChk : Bool :=
  (List.range 65).all fun j => within (atanPt 40 ((j : ℚ) / 64)) (atanTab.getD j top)

lemma logTabChk_ok : logTabChk = true := by decide +kernel

lemma atanTabChk_ok : atanTabChk = true := by decide +kernel

lemma mem_logTab (j : ℕ) : (logTab.getD j top).mem (Real.log (1 + (j : ℝ) / 64)) := by
  by_cases hj : j < 64
  · have h := List.all_eq_true.1 logTabChk_ok j (List.mem_range.2 hj)
    have := mem_of_within (mem_logPt 60 (1 + (j : ℚ) / 64)) h
    push_cast at this
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [logTab]; omega)]
    trivial

lemma mem_atanTab (j : ℕ) : (atanTab.getD j top).mem (Real.arctan ((j : ℝ) / 64)) := by
  by_cases hj : j < 65
  · have h := List.all_eq_true.1 atanTabChk_ok j (List.mem_range.2 hj)
    have := mem_of_within (mem_atanPt 40 ((j : ℚ) / 64)) h
    push_cast at this
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [atanTab]; omega)]
    trivial

def e2 (q : ℚ) : ℤ :=
  let k0 : ℤ := (q.num.natAbs.log2 : ℤ) - (q.den.log2 : ℤ)
  if q / 2 ^ k0 < 1 then k0 - 1 else k0

def logF (q : ℚ) : IV :=
  if 0 < q then
    let m := e2 q
    let r := q / 2 ^ m
    let j := (⌊(r - 1) * 64⌋).toNat
    let t : ℚ := 1 + (j : ℚ) / 64
    ((log2I.smul (m : ℚ)).add ((logTab.getD j top).add (logOneSub (1 - r / t) 4))).round 40
  else top

theorem mem_logF (q : ℚ) : (logF q).mem (Real.log q) := by
  unfold logF
  split_ifs with hq
  · apply mem_round
    set m := e2 q
    set r : ℚ := q / 2 ^ m
    set j := (⌊(r - 1) * 64⌋).toNat
    set t : ℚ := 1 + (j : ℚ) / 64
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have ht : (0 : ℝ) < (t : ℝ) := by simp only [t]; push_cast; positivity
    have hr : (0 : ℝ) < (r : ℝ) := by simp only [r]; push_cast; positivity
    have hsplit : Real.log q = (m : ℝ) * Real.log 2 + Real.log (1 + (j : ℝ) / 64) +
        Real.log (1 - ((1 - r / t : ℚ) : ℝ)) := by
      have e1 : (1 : ℝ) - ((1 - r / t : ℚ) : ℝ) = (r : ℝ) / t := by push_cast; ring
      have e3 : (1 : ℝ) + (j : ℝ) / 64 = (t : ℝ) := by simp only [t]; push_cast; ring
      have e4 : (q : ℝ) = (2 : ℝ) ^ m * ((t : ℝ) * ((r : ℝ) / t)) := by
        have hr' : (r : ℝ) = (q : ℝ) / (2 : ℝ) ^ m := by simp only [r]; push_cast; ring
        rw [hr']; field_simp
      rw [e1, e3, e4, Real.log_mul h2.ne' (by positivity), Real.log_mul ht.ne' (by positivity),
        Real.log_zpow]
      ring
    rw [hsplit, add_assoc]
    have hm := mem_smul (m : ℚ) mem_log2I
    push_cast at hm
    exact mem_add hm (mem_add (mem_logTab j) (mem_logOneSub (1 - r / t) 4))
  · trivial

def atanR (x : ℚ) : IV :=
  let j := (⌊x * 64⌋).toNat
  let t : ℚ := (j : ℚ) / 64
  (atanTab.getD j top).add (atanSmall 3 ((x - t) / (1 + x * t)))

lemma arctan_split {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Real.arctan x = Real.arctan t + Real.arctan ((x - t) / (1 + x * t)) := by
  have h1 : 0 < 1 + x * t := by positivity
  have hlt : t * ((x - t) / (1 + x * t)) < 1 := by
    rw [mul_div_assoc', div_lt_one h1]; nlinarith [sq_nonneg t]
  rw [Real.arctan_add hlt]
  congr 1
  have h2 : (1 : ℝ) - t * ((x - t) / (1 + x * t)) = (1 + t ^ 2) / (1 + x * t) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

lemma mem_atanR {x : ℚ} (hx : 0 ≤ x) : (atanR x).mem (Real.arctan x) := by
  unfold atanR
  set j := (⌊x * 64⌋).toNat
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have ht : (0 : ℝ) ≤ (j : ℝ) / 64 := by positivity
  rw [arctan_split hx' ht]
  have := mem_add (mem_atanTab j) (mem_atanSmall 3 ((x - (j : ℚ) / 64) / (1 + x * ((j : ℚ) / 64))))
  push_cast at this
  exact this

def atanF (x : ℚ) : IV :=
  if x < 0 then top
  else if x ≤ 1 then (atanR x).round 40
  else ((piI.smul (1 / 2)).sub (atanR (1 / x))).round 40

theorem mem_atanF (x : ℚ) : (atanF x).mem (Real.arctan x) := by
  unfold atanF
  split_ifs with h0 h1
  · trivial
  · exact mem_round _ (mem_atanR (not_lt.1 h0))
  · apply mem_round
    have hxq : (0 : ℚ) < x := lt_of_lt_of_le one_pos (le_of_lt (not_le.1 h1))
    have hx : (0 : ℝ) < x := by exact_mod_cast hxq
    rw [arctan_eq_half_sub hx]
    have h := mem_sub (mem_smul (1 / 2) mem_piI)
      (mem_atanR (x := 1 / x) (by positivity))
    push_cast at h ⊢
    convert h using 1; ring

end Beta38.Analytic.CE
