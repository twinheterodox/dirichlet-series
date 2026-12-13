module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Point.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Potential

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real BetaIrr.Interval BetaIrr.Interval.IV
open Beta38.Analytic

def JI (u y : ℚ) : IV :=
  if u = 0 then ofRat 0
  else ((((logF (u ^ 2 + y ^ 2)).smul (1 / 2)).add (ofRat (-1))).smul u).add ((atanF (u / y)).smul y)

lemma mem_JI (u y : ℚ) : (JI u y).mem (Jf u y) := by
  unfold JI
  split_ifs with hu
  · subst hu
    have : Jf ((0 : ℚ) : ℝ) (y : ℝ) = ((0 : ℚ) : ℝ) := by simp [Jf]
    rw [this]; exact mem_ofRat 0
  · have h1 := mem_smul (1 / 2) (mem_logF (u ^ 2 + y ^ 2))
    have h2 := mem_add h1 (mem_ofRat (-1))
    have h3 := mem_smul u h2
    have h4 := mem_add h3 (mem_smul y (mem_atanF (u / y)))
    unfold Jf
    push_cast at h4 ⊢
    convert h4 using 2; ring

def II (a y : ℚ) : IV := (JI (1 + 6 * y + a) y).sub (JI (1 + 6 * y - a) y)

lemma mem_II {a y : ℚ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : 0 < y ∨ a < 1) :
    (II a y).mem (Iint a y) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have h' : (0 : ℝ) < y ∨ (a : ℝ) < 1 := by
    rcases h with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rw [Iint_closed ha' hy' h']
  have := mem_sub (mem_JI (1 + 6 * y + a) y) (mem_JI (1 + 6 * y - a) y)
  push_cast at this
  exact this

def amultRest : List (ℚ × ℕ) :=
  [(556 / 1000, 7), (555 / 1000, 2), (554 / 1000, 1), (550 / 1000, 1), (545 / 1000, 1), (538 / 1000, 1), (531 / 1000, 1), (524 / 1000, 1), (518 / 1000, 1), (512 / 1000, 1), (508 / 1000, 1), (504 / 1000, 1), (499 / 1000, 1), (495 / 1000, 1), (489 / 1000, 1), (481 / 1000, 1), (472 / 1000, 1), (462 / 1000, 1), (453 / 1000, 1), (443 / 1000, 1)]

lemma sum_alpha (y : ℝ) : ∑ i, Iint (alpha i) y =
    7 * Iint astar y + (amultRest.map fun p => (p.2 : ℝ) * Iint (p.1 : ℝ) y).sum := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, alpha, profileA, amultRest, astar, List.map,
    List.sum_cons, List.sum_nil]
  norm_num
  ring

def restB (y : ℚ) : List (ℚ × ℕ) → Bool × ℚ
  | [] => (true, 0)
  | (a, m) :: rest =>
    match II a y with
    | ival l _ => ((restB y rest).1, m * l + (restB y rest).2)
    | top => (false, 0)

lemma restB_sound {y : ℚ} (hy : 0 ≤ y) :
    ∀ L : List (ℚ × ℕ), (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < 1) → (restB y L).1 = true →
      ((restB y L).2 : ℝ) ≤ (L.map fun p => (p.2 : ℝ) * Iint (p.1 : ℝ) y).sum
  | [], _, _ => by simp [restB]
  | (a, m) :: rest, hL, hok => by
    have ha := hL (a, m) (by simp)
    have hrest := restB_sound hy rest (fun p hp => hL p (by simp [hp]))
    have hI := mem_II ha.1 hy (Or.inr ha.2)
    simp only [restB] at hok ⊢
    revert hok hI
    generalize II a y = I
    intro hok hI
    cases I with
    | top => simp at hok
    | ival l u =>
      simp only at hok ⊢
      have := hrest hok
      simp only [List.map_cons, List.sum_cons]
      push_cast
      have hm : (m : ℝ) * l ≤ m * Iint a y := mul_le_mul_of_nonneg_left hI.1 (by positivity)
      linarith

def zr (y : ℚ) : ℚ := (1 + 6 * y) ^ 2 - y ^ 2
def zi (y : ℚ) : ℚ := 2 * (1 + 6 * y) * y

def d2 : ℚ := 1 / 2500

structure CD where
  Dp : ℚ
  lp : ℚ
  LDp : ℚ
  Dm : ℚ
  lm : ℚ
  LDm : ℚ

def cenPt (y : ℚ) (c : ℚ × ℚ) : Bool × CD :=
  match logF (max ((zr y - c.1) ^ 2 + (zi y - c.2) ^ 2) d2) with
  | top => (false, ⟨0, 0, 0, 0, 0, 0⟩)
  | ival _ L =>
    if c.2 = 0 then
      (true, ⟨(zr y - c.1) ^ 2 + (zi y - c.2) ^ 2, |zr y - c.1| + |zi y - c.2|, L,
        (zr y - c.1) ^ 2 + (zi y - c.2) ^ 2, |zr y - c.1| + |zi y - c.2|, L⟩)
    else
      match logF (max ((zr y - c.1) ^ 2 + (zi y + c.2) ^ 2) d2) with
      | top => (false, ⟨0, 0, 0, 0, 0, 0⟩)
      | ival _ L' =>
        (true, ⟨(zr y - c.1) ^ 2 + (zi y - c.2) ^ 2, |zr y - c.1| + |zi y - c.2|, L,
          (zr y - c.1) ^ 2 + (zi y + c.2) ^ 2, |zr y - c.1| + |zi y + c.2|, L'⟩)

def CDok (y : ℝ) (ξ : ℂ) (d : CD) : Prop :=
  ‖zPt y ^ 2 - ξ‖ ^ 2 = d.Dp ∧ ‖zPt y ^ 2 - ξ‖ ≤ d.lp ∧ Real.log (max (d.Dp : ℝ) (1 / 2500)) ≤ d.LDp ∧
  ‖zPt y ^ 2 - (starRingEnd ℂ) ξ‖ ^ 2 = d.Dm ∧ ‖zPt y ^ 2 - (starRingEnd ℂ) ξ‖ ≤ d.lm ∧
  Real.log (max (d.Dm : ℝ) (1 / 2500)) ≤ d.LDm

lemma cast_zr (y : ℚ) : ((zr y : ℚ) : ℝ) = (1 + 6 * (y : ℝ)) ^ 2 - (y : ℝ) ^ 2 := by
  simp [zr]
lemma cast_zi (y : ℚ) : ((zi y : ℚ) : ℝ) = 2 * (1 + 6 * (y : ℝ)) * y := by
  simp [zi]

lemma logF_max_le {D L l : ℚ} (h : logF (max D d2) = ival l L) :
    Real.log (max (D : ℝ) (1 / 2500)) ≤ L := by
  have := mem_logF (max D d2)
  rw [h] at this
  have e : (((max D d2 : ℚ)) : ℝ) = max (D : ℝ) (1 / 2500) := by simp [d2]
  rw [← e]; exact this.2

lemma cenPt_sound (y : ℚ) (c : ℚ × ℚ) (h : (cenPt y c).1 = true) :
    CDok y (cpt c) (cenPt y c).2 := by
  have hn : ∀ s : ℚ, ‖zPt (y : ℝ) ^ 2 - (⟨(c.1 : ℝ), (s : ℝ)⟩ : ℂ)‖ ^ 2 =
      (((zr y - c.1) ^ 2 + (zi y - s) ^ 2 : ℚ) : ℝ) := by
    intro s; rw [norm_sq_sub]; push_cast [cast_zr, cast_zi]; ring
  have hl : ∀ s : ℚ, ‖zPt (y : ℝ) ^ 2 - (⟨(c.1 : ℝ), (s : ℝ)⟩ : ℂ)‖ ≤
      ((|zr y - c.1| + |zi y - s| : ℚ) : ℝ) := by
    intro s; have := norm_le_l1 (y : ℝ) c.1 s; push_cast [cast_zr, cast_zi]; exact this
  have hconj : (starRingEnd ℂ) (cpt c) = ⟨(c.1 : ℝ), ((-c.2 : ℚ) : ℝ)⟩ := by
    rw [cpt, conj_mk]; push_cast; rfl
  have hc : cpt c = ⟨(c.1 : ℝ), (c.2 : ℝ)⟩ := rfl
  unfold cenPt at h ⊢
  revert h
  generalize hL1 : logF (max ((zr y - c.1) ^ 2 + (zi y - c.2) ^ 2) d2) = I1
  cases I1 with
  | top => simp
  | ival l L =>
    intro h
    simp only at h ⊢
    split_ifs at h ⊢ with hq
    · have hconj' : (starRingEnd ℂ) (cpt c) = cpt c := by
        rw [hconj, hc, hq]; simp
      simp only [CDok]
      rw [hconj', hc]
      refine ⟨hn _, hl _, logF_max_le hL1, hn _, hl _, logF_max_le hL1⟩
    · revert h
      generalize hL2 : logF (max ((zr y - c.1) ^ 2 + (zi y + c.2) ^ 2) d2) = I2
      cases I2 with
      | top => simp
      | ival l' L' =>
        intro _
        simp only
        have e2 : zi y + c.2 = zi y - (-c.2) := by ring
        simp only [CDok]
        rw [hconj, hc]
        refine ⟨hn _, hl _, logF_max_le hL1, ?_, ?_, logF_max_le hL2⟩
        · rw [e2]; exact hn _
        · rw [e2]; exact hl _

structure PD where
  ok : Bool
  A : ℚ
  B : ℚ
  cs : List CD

def astarQ : ℚ := 557 / 1000

def ptData (cen : List (ℚ × ℚ)) (y : ℚ) : PD :=
  match II 1 y, II astarQ y with
  | ival _ h1, ival l2 h2 =>
    ⟨(restB y amultRest).1 && (cen.map (cenPt y)).all (·.1), 5 * (h1 - l2),
      7 * l2 - 5 * h2 + (restB y amultRest).2, (cen.map (cenPt y)).map (·.2)⟩
  | _, _ => ⟨false, 0, 0, []⟩

def PDok (cen : List (ℚ × ℚ)) (y : ℚ) (p : PD) : Prop :=
  (0 < y → Aof y ≤ p.A) ∧ (p.B : ℝ) ≤ Bof y ∧ List.Forall₂ (fun c d => CDok y (cpt c) d) cen p.cs

lemma amultRest_range : ∀ p ∈ amultRest, 0 ≤ p.1 ∧ p.1 < 1 := by decide +kernel

lemma forall₂_map (y : ℚ) : ∀ cen : List (ℚ × ℚ), (cen.map (cenPt y)).all (·.1) = true →
    List.Forall₂ (fun c d => CDok y (cpt c) d) cen ((cen.map (cenPt y)).map (·.2))
  | [], _ => List.Forall₂.nil
  | c :: cs, h => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    exact List.Forall₂.cons (cenPt_sound y c h.1) (forall₂_map y cs h.2)

theorem ptData_sound (cen : List (ℚ × ℚ)) {y : ℚ} (hy : 0 ≤ y) (h : (ptData cen y).ok = true) :
    PDok cen y (ptData cen y) := by
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hs : (0 : ℚ) ≤ astarQ := by norm_num [astarQ]
  have hs1 : astarQ < 1 := by norm_num [astarQ]
  have hIs := mem_II hs hy (Or.inr hs1)
  have hcast : ((astarQ : ℚ) : ℝ) = astar := by norm_num [astarQ, astar]
  rw [hcast] at hIs
  unfold ptData at h ⊢
  revert h
  generalize hI1 : II 1 y = I1
  generalize hI2 : II astarQ y = I2
  rw [hI2] at hIs
  cases I1 with
  | top => cases I2 <;> simp
  | ival l1 h1 =>
    cases I2 with
    | top => simp
    | ival l2 h2 =>
      intro h
      simp only [Bool.and_eq_true] at h
      refine ⟨fun hy0 => ?_, ?_, forall₂_map y cen h.2⟩
      · have hI1' := mem_II (a := 1) (y := y) (by norm_num) hy (Or.inl hy0)
        rw [hI1] at hI1'
        push_cast at hI1'
        unfold Aof
        push_cast
        linarith [hI1'.2, hIs.1]
      · have hr := restB_sound hy amultRest amultRest_range h.1
        unfold Bof
        rw [sum_alpha]
        push_cast
        nlinarith [hIs.1, hIs.2]

end Beta38.Analytic.CE
