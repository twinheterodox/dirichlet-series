module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/Cert/Checker.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.Cert.Point

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CE

open Real BetaIrr.Interval BetaIrr.Interval.IV
open Beta38.Analytic

def dlt : ℚ := 1 / 50

def khat (e D0 l0 L0 D1 l1 L1 : ℚ) : ℚ :=
  max L0 L1 / 2 + (2 * e * max (max l0 l1) dlt + e * e) / max (max D0 D1) d2 / 2

def SC : ℚ := 1099511627776

def rup (x : ℚ) : ℚ := (⌈x * SC⌉ : ℚ) / SC

lemma le_rup (x : ℚ) : x ≤ rup x := by
  unfold rup
  rw [le_div_iff₀ (by norm_num [SC])]
  exact Int.le_ceil _

def cellK (e : ℚ) : List CD → List CD → List ℚ
  | a :: as, b :: bs =>
    rup (khat e a.Dp a.lp a.LDp b.Dp b.lp b.LDp + khat e a.Dm a.lm a.LDm b.Dm b.lm b.LDm) :: cellK e as bs
  | _, _ => []

def dotQ : List ℕ → List ℚ → ℚ
  | n :: ns, k :: ks => n * k + dotQ ns ks
  | _, _ => 0

def piLo : ℚ := 314159265358979323846 / 10 ^ 20

structure Cfg where
  cen : List (ℚ × ℚ)
  knots : List (ℚ × List ℕ × ℚ)
  Shi : ℚ

def knotsOk (G : ℚ) (Kh : List ℚ) : List (ℚ × List ℕ × ℚ) → Bool
  | [] => true
  | (c, row, h) :: rest => decide (0 ≤ c) && decide (G + c * dotQ row Kh ≤ h) && knotsOk G Kh rest

def cellOk (cfg : Cfg) (y0 y1 : ℚ) (p0 p1 : PD) : Bool :=
  p0.ok && p1.ok && decide (0 ≤ y0) && decide (y0 < y1) &&
    knotsOk (rup (cfg.Shi + p1.A - p0.B - piLo * y0)) (cellK (37 * (y1 - y0) ^ 2 / 4) p0.cs p1.cs) cfg.knots

def chain (cfg : Cfg) : ℚ → PD → List ℚ → Bool
  | _, _, [] => true
  | y0, p0, y1 :: ys => cellOk cfg y0 y1 p0 (ptData cfg.cen y1) && chain cfg y1 (ptData cfg.cen y1) ys

def gridOk (cfg : Cfg) (y0 : ℚ) (ys : List ℚ) : Bool := chain cfg y0 (ptData cfg.cen y0) ys

def lastOf : ℚ → List ℚ → ℚ
  | y, [] => y
  | _, y :: ys => lastOf y ys

def potL : List ℕ → List (ℚ × ℚ) → ℝ → ℝ
  | n :: ns, c :: cs, y => n * Kxi (cpt c) y + potL ns cs y
  | _, _, _ => 0

def base (y : ℝ) : ℝ := Gfun y - Real.pi * y

def KnotProp (cfg : Cfg) (y : ℝ) : Prop :=
  ∀ k ∈ cfg.knots, base y + k.1 * potL k.2.1 cfg.cen y ≤ k.2.2

lemma khat_cast (e D0 l0 L0 D1 l1 L1 : ℚ) : ((khat e D0 l0 L0 D1 l1 L1 : ℚ) : ℝ) =
    max (L0 : ℝ) L1 / 2 + (2 * e * max (max (l0 : ℝ) l1) (1 / 50) + e * e) /
      max (max (D0 : ℝ) D1) (1 / 2500) / 2 := by
  simp [khat, dlt, d2]

lemma Kxi_cell {ξ : ℂ} {y0 y1 : ℚ} {d0 d1 : CD} (h0 : CDok y0 ξ d0) (h1 : CDok y1 ξ d1) {y : ℝ}
    (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1) :
    Kxi ξ y ≤ ((rup (khat (37 * (y1 - y0) ^ 2 / 4) d0.Dp d0.lp d0.LDp d1.Dp d1.lp d1.LDp +
      khat (37 * (y1 - y0) ^ 2 / 4) d0.Dm d0.lm d0.LDm d1.Dm d1.lm d1.LDm) : ℚ) : ℝ) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h0
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h1
  have he : (0 : ℝ) ≤ 37 * ((y1 : ℝ) - y0) ^ 2 / 4 := by positivity
  have hp := log_cell_bound (norm_nonneg _) (norm_nonneg _) he (chord_bound ξ hy0 hy1) a1 b1 a2 b2 a3 b3
  have hm := log_cell_bound (norm_nonneg _) (norm_nonneg _) he
    (chord_bound ((starRingEnd ℂ) ξ) hy0 hy1) a4 b4 a5 b5 a6 b6
  have hr := le_rup (khat (37 * (y1 - y0) ^ 2 / 4) d0.Dp d0.lp d0.LDp d1.Dp d1.lp d1.LDp +
      khat (37 * (y1 - y0) ^ 2 / 4) d0.Dm d0.lm d0.LDm d1.Dm d1.lm d1.LDm)
  have hr' : (((khat (37 * (y1 - y0) ^ 2 / 4) d0.Dp d0.lp d0.LDp d1.Dp d1.lp d1.LDp +
      khat (37 * (y1 - y0) ^ 2 / 4) d0.Dm d0.lm d0.LDm d1.Dm d1.lm d1.LDm : ℚ)) : ℝ) ≤
      ((rup (khat (37 * (y1 - y0) ^ 2 / 4) d0.Dp d0.lp d0.LDp d1.Dp d1.lp d1.LDp +
      khat (37 * (y1 - y0) ^ 2 / 4) d0.Dm d0.lm d0.LDm d1.Dm d1.lm d1.LDm) : ℚ) : ℝ) := by
    exact_mod_cast hr
  rw [Rat.cast_add, khat_cast, khat_cast] at hr'
  push_cast at hr'
  unfold Kxi delta
  linarith

lemma cellK_sound {y0 y1 : ℚ} {y : ℝ} (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1) :
    ∀ (cen : List (ℚ × ℚ)) (c0 c1 : List CD),
      List.Forall₂ (fun c d => CDok y0 (cpt c) d) cen c0 →
      List.Forall₂ (fun c d => CDok y1 (cpt c) d) cen c1 →
      List.Forall₂ (fun (c : ℚ × ℚ) (k : ℚ) => Kxi (cpt c) y ≤ (k : ℝ)) cen (cellK (37 * (y1 - y0) ^ 2 / 4) c0 c1)
  | [], [], [], _, _ => by simp [cellK]
  | c :: cs, a :: as, b :: bs, h0, h1 => by
    rw [List.forall₂_cons] at h0 h1
    simp only [cellK]
    exact List.Forall₂.cons (Kxi_cell h0.1 h1.1 hy0 hy1) (cellK_sound hy0 hy1 cs as bs h0.2 h1.2)

lemma dot_sound {y : ℝ} : ∀ (row : List ℕ) (cen : List (ℚ × ℚ)) (Kh : List ℚ),
    List.Forall₂ (fun (c : ℚ × ℚ) (k : ℚ) => Kxi (cpt c) y ≤ (k : ℝ)) cen Kh → potL row cen y ≤ dotQ row Kh
  | [], _, _, _ => by simp [potL, dotQ]
  | n :: ns, [], _, h => by
    cases h; simp [potL, dotQ]
  | n :: ns, c :: cs, Kh, h => by
    cases h with
    | cons hk hrest =>
      simp only [potL, dotQ]
      push_cast
      have := dot_sound ns cs _ hrest
      have : (n : ℝ) * Kxi (cpt c) y ≤ n * _ := mul_le_mul_of_nonneg_left hk (by positivity)
      linarith

lemma knotsOk_sound {G : ℚ} {Kh : List ℚ} {cen : List (ℚ × ℚ)} {y : ℝ} (hG : base y ≤ G)
    (hK : List.Forall₂ (fun (c : ℚ × ℚ) (k : ℚ) => Kxi (cpt c) y ≤ (k : ℝ)) cen Kh) :
    ∀ L : List (ℚ × List ℕ × ℚ), knotsOk G Kh L = true →
      ∀ k ∈ L, base y + k.1 * potL k.2.1 cen y ≤ k.2.2
  | [], _ => by simp
  | (c, row, h) :: rest, hok => by
    simp only [knotsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hc, hle⟩, hrest⟩ := hok
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · simp only
      have hd := dot_sound row cen Kh hK
      have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
      have hle' : ((G + c * dotQ row Kh : ℚ) : ℝ) ≤ h := by exact_mod_cast hle
      push_cast at hle'
      nlinarith [mul_le_mul_of_nonneg_left hd hc']
    · exact knotsOk_sound hG hK rest hrest k hk

theorem cellOk_sound (cfg : Cfg) (hS : Sconst ≤ cfg.Shi) {y0 y1 : ℚ} {p0 p1 : PD}
    (h : cellOk cfg y0 y1 p0 p1 = true) (h0 : PDok cfg.cen y0 p0) (h1 : PDok cfg.cen y1 p1)
    {y : ℝ} (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1) : KnotProp cfg y := by
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, hy0n⟩, hlt⟩, hk⟩ := h
  have hy0' : (0 : ℝ) ≤ y0 := by exact_mod_cast hy0n
  have hy1pos : 0 < y1 := lt_of_le_of_lt hy0n hlt
  have hA := h1.1 hy1pos
  have hB := h0.2.1
  have hy : 0 ≤ y := hy0'.trans hy0
  have hAm := Aof_mono hy hy1
  have hBm := Bof_mono hy0' hy0
  have hpi : ((piLo : ℚ) : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20; simp only [piLo]; push_cast; norm_num at this ⊢; linarith
  have hpiy : ((piLo : ℚ) : ℝ) * y0 ≤ Real.pi * y := by
    have := Real.pi_pos
    calc ((piLo : ℚ) : ℝ) * y0 ≤ Real.pi * y0 := mul_le_mul_of_nonneg_right hpi hy0'
      _ ≤ Real.pi * y := mul_le_mul_of_nonneg_left hy0 this.le
  have hG : base y ≤ ((rup (cfg.Shi + p1.A - p0.B - piLo * y0) : ℚ) : ℝ) := by
    have hr : ((cfg.Shi + p1.A - p0.B - piLo * y0 : ℚ) : ℝ) ≤
        ((rup (cfg.Shi + p1.A - p0.B - piLo * y0) : ℚ) : ℝ) := by exact_mod_cast le_rup _
    push_cast at hr
    unfold base
    rw [Gfun_eq]
    linarith
  have hK := cellK_sound hy0 hy1 cfg.cen p0.cs p1.cs h0.2.2 h1.2.2
  exact knotsOk_sound hG hK cfg.knots hk

theorem chain_sound (cfg : Cfg) (hS : Sconst ≤ cfg.Shi) :
    ∀ (ys : List ℚ) (y0 : ℚ) (p0 : PD), chain cfg y0 p0 ys = true → PDok cfg.cen y0 p0 → ys ≠ [] →
      ∀ y : ℝ, (y0 : ℝ) ≤ y → y ≤ lastOf y0 ys → KnotProp cfg y
  | [], _, _, _, _, hne => absurd rfl hne
  | y1 :: ys, y0, p0, h, hp0, _ => by
    intro y hy0 hy1
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    have hc' := hc
    simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨⟨⟨⟨_, hok1⟩, hy0n⟩, hlt⟩, _⟩ := hc'
    have hp1 := ptData_sound cfg.cen (le_of_lt (lt_of_le_of_lt hy0n hlt)) hok1
    rcases le_or_gt y y1 with hy | hy
    · exact cellOk_sound cfg hS hc hp0 hp1 hy0 hy
    · cases ys with
      | nil => simp only [lastOf] at hy1; linarith
      | cons y2 ys' =>
        exact chain_sound cfg hS (y2 :: ys') y1 _ hrest hp1 (by simp) y hy.le (by simpa [lastOf] using hy1)

theorem gridOk_sound (cfg : Cfg) (hS : Sconst ≤ cfg.Shi) {y0 : ℚ} {ys : List ℚ}
    (h : gridOk cfg y0 ys = true) (hne : ys ≠ []) :
    ∀ y : ℝ, (y0 : ℝ) ≤ y → y ≤ lastOf y0 ys → KnotProp cfg y := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons y1 ys =>
    have h' := h
    simp only [gridOk, chain, Bool.and_eq_true] at h'
    have hc := h'.1
    simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hok0, _⟩, hy0n⟩, _⟩, _⟩ := hc
    exact chain_sound cfg hS _ y0 _ h (ptData_sound cfg.cen hy0n hok0) hne

end Beta38.Analytic.CE
