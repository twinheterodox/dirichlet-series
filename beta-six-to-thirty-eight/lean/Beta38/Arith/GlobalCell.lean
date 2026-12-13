module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalCell.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.Interfaces
public import Beta38.Arith.GlobalCheck

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Finset

theorem le_ediv_iff {a b c : ℤ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b :=
  ⟨fun h => (mul_le_mul_of_nonneg_right h hc.le).trans (Int.ediv_mul_le b hc.ne'),
    Int.le_ediv_of_mul_le hc⟩

theorem natCast_div' (a b : ℕ) : ((a / b : ℕ) : ℤ) = (a : ℤ) / (b : ℤ) := Int.ofNat_ediv_ofNat.symm

theorem Zc_ge (p n r : ℕ) (hp : 0 < p) :
    ((bN n : ℤ) + r) / p + ((bN n : ℤ) - r) / p + 1 ≤ Zc p n r := by
  set M : ℤ := (bN n : ℤ)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  set j1 : ℤ := -((M + r) / p)
  set j2 : ℤ := (M - r) / p
  have hcard : (Icc j1 j2).card ≤ Zc p n r := by
    unfold Zc
    apply Finset.card_le_card_of_injOn (fun j : ℤ => (r : ℤ) + j * p)
    · intro j hj
      have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      have h1 : j * p ≤ j2 * p := mul_le_mul_of_nonneg_right hj'.2 hp'.le
      have h2 : j1 * p ≤ j * p := mul_le_mul_of_nonneg_right hj'.1 hp'.le
      have h3 : j2 * p ≤ M - r := Int.ediv_mul_le _ hp'.ne'
      have h4 : (M + r) / p * p ≤ M + r := Int.ediv_mul_le _ hp'.ne'
      have h5 : j1 * p = -((M + r) / p * p) := by simp only [j1]; ring
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      exact (Int.modEq_iff_dvd.mpr ⟨-j, by ring⟩)
    · intro a _ b _ hab
      have : a * p = b * p := by simpa using hab
      exact mul_right_cancel₀ hp'.ne' this
  have e : j2 + 1 - j1 = (M + r) / p + (M - r) / p + 1 := by simp only [j1, j2]; ring
  rw [Int.card_Icc, e] at hcard
  exact (Int.self_le_toNat _).trans (by exact_mod_cast hcard)

theorem poleCount_le (p a r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (poleCount p a r : ℤ) ≤
      max 0 ((2 * (a : ℤ) - 1 - 2 * r - p) / (2 * p) + (2 * (a : ℤ) - 1 + 2 * r + p) / (2 * p) + 1) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h2p : (0 : ℤ) < 2 * p := by linarith
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  set q1 : ℤ := (2 * (a : ℤ) - 1 - 2 * r - p) / (2 * p)
  set q2 : ℤ := (2 * (a : ℤ) - 1 + 2 * r + p) / (2 * p)
  have key : ∀ c ∈ (Finset.Ico (-(a : ℤ)) a).filter (fun c : ℤ => 2 * c + 1 ≡ 2 * (r : ℤ) [ZMOD p]),
      (2 * c + 1 - 2 * r - p) / (2 * p) * (2 * p) = 2 * c + 1 - 2 * r - p := by
    intro c hc
    have hmod := (Finset.mem_filter.mp hc).2
    obtain ⟨t, ht⟩ := (Int.ModEq.dvd hmod.symm)
    have hX : 2 * c + 1 - 2 * r - p = p * (t - 1) := by linarith
    have hpk : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    have heven : Even (t - 1) := by
      by_contra hne
      rw [Int.not_even_iff_odd] at hne
      obtain ⟨s, hs⟩ := hne
      have ht' : t = 2 * s + 2 := by linarith
      have h1 : 2 * (c - r - k) = 2 * (2 * (k * s) + k + s) + 1 := by
        rw [hpk, ht'] at hX; linarith
      generalize k * s = u at h1
      omega
    obtain ⟨s, hs⟩ := heven
    have : 2 * c + 1 - 2 * r - p = s * (2 * p) := by rw [hX, hs]; ring
    rw [this, Int.mul_ediv_cancel _ h2p.ne']
  have hcard : ((Finset.Ico (-(a : ℤ)) a).filter (fun c : ℤ => 2 * c + 1 ≡ 2 * (r : ℤ) [ZMOD p])).card ≤
      (Icc (-q2) q1).card := by
    apply Finset.card_le_card_of_injOn (fun c : ℤ => (2 * c + 1 - 2 * r - p) / (2 * p))
    · intro c hc
      have hc' := Finset.mem_coe.mp hc
      have hk' := key c hc'
      have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hc').1
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · have : -((2 * c + 1 - 2 * r - p) / (2 * p)) ≤ q2 := by
          apply Int.le_ediv_of_mul_le h2p
          nlinarith
        linarith
      · apply Int.le_ediv_of_mul_le h2p
        nlinarith
    · intro c1 hc1 c2 hc2 heq
      have e1 := key c1 (Finset.mem_coe.mp hc1)
      have e2 := key c2 (Finset.mem_coe.mp hc2)
      simp only at heq
      rw [heq] at e1
      linarith
  rw [Int.card_Icc] at hcard
  have e : q1 + 1 - -q2 = q1 + q2 + 1 := by ring
  rw [e] at hcard
  have h := (Int.toNat_eq_max (q1 + q2 + 1))
  unfold poleCount
  calc (((Finset.Ico (-(a : ℤ)) a).filter (fun c : ℤ => 2 * c + 1 ≡ 2 * (r : ℤ) [ZMOD p])).card : ℤ)
      ≤ ((q1 + q2 + 1).toNat : ℤ) := by exact_mod_cast hcard
    _ = max 0 (q1 + q2 + 1) := by rw [h, max_comm]

theorem ediv_mono_cross {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [le_ediv_iff hd]
  have h1 : a / b * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h2 : a / b * d * b ≤ c * b := by
    calc a / b * d * b = (a / b * b) * d := by ring
      _ ≤ a * d := mul_le_mul_of_nonneg_right h1 hd.le
      _ ≤ c * b := h
  exact le_of_mul_le_mul_right h2 hb

theorem lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (by omega)] at h
  exact Bool.noConfusion h

theorem natsub_cast_le (a b : ℕ) (X : ℤ) (h : (a : ℤ) - b ≤ X) : ((a - b : ℕ) : ℤ) ≤ max 0 X := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact le_max_of_le_right h
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

section Box

variable {M p r G : ℤ} {l h yl yh : ℕ}

theorem zloN_eq_t {G2 l h yl yh : ℕ} (hb : yh ≤ G2) :
    zloN G2 l h yl yh = (G2 + yl) / (2 * h) + (G2 - yh) / (2 * h) + 1 := by
  simp [zloN, Nat.ble_eq_true_of_le hb]

theorem zloN_eq_f {G2 l h yl yh : ℕ} (hb : G2 < yh) :
    zloN G2 l h yl yh = (G2 + yl) / (2 * h) + 1 - (yh - G2 + 2 * l - 1) / (2 * l) := by
  have : Nat.ble yh G2 = false := by
    cases hc : Nat.ble yh G2
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
  simp [zloN, this]

theorem zloN_le {G2 : ℕ} (hG2 : (G2 : ℤ) = 2 * G) (hG : 0 < G) (hM : 0 < M) (hp : 0 < p) (_hr : 0 ≤ r)
    (hl0 : 0 < l) (hl : (l : ℤ) * M < G * p) (hh : G * p ≤ (h : ℤ) * M)
    (hyl : (yl : ℤ) * M ≤ 2 * G * r) (hyh : 2 * G * r ≤ (yh : ℤ) * M) :
    (zloN G2 l h yl yh : ℤ) ≤ max 0 ((M + r) / p + (M - r) / p + 1) := by
  have hGp : 0 < G * p := mul_pos hG hp
  have hh0 : (0 : ℤ) < h := by
    by_contra hc
    have : (h : ℤ) = 0 := by omega
    rw [this, zero_mul] at hh
    linarith
  have hA : ((G2 + yl : ℕ) : ℤ) / ((2 * h : ℕ) : ℤ) ≤ (M + r) / p := by
    push_cast
    apply ediv_mono_cross (by linarith) hp
    have e1 : (2 * G + (yl : ℤ)) * (G * p) ≤ (2 * G + yl) * (h * M) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    have e2 : (h : ℤ) * (yl * M) ≤ h * (2 * G * r) := mul_le_mul_of_nonneg_left hyl (by positivity)
    have e3 : G * ((2 * G + yl) * p) ≤ G * ((M + r) * (2 * h)) := by linarith
    rw [hG2]
    exact le_of_mul_le_mul_left e3 hG
  rcases Nat.lt_or_ge G2 yh with hlt | hle
  · rw [zloN_eq_f hlt]
    set z2 := (yh - G2 + 2 * l - 1) / (2 * l) with hz2
    have hz2' : yh - G2 + 2 * l - 1 < z2 * (2 * l) + 2 * l := Nat.lt_div_mul_add (by omega)
    have hC : -(z2 : ℤ) ≤ (M - r) / p := by
      rw [le_ediv_iff hp]
      have e0 : ((yh : ℤ) - G2) ≤ z2 * (2 * l) := by
        have hw : ((z2 * (2 * l) : ℕ) : ℤ) = z2 * (2 * l) := by push_cast; ring
        rw [← hw]
        generalize z2 * (2 * l) = w at hz2'
        omega
      have e1 : (z2 : ℤ) * (2 * (l * M)) ≤ z2 * (2 * (G * p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : ((yh : ℤ) - G2) * M ≤ z2 * (2 * l) * M := mul_le_mul_of_nonneg_right e0 hM.le
      have e3 : G * (-(z2 : ℤ) * p) ≤ G * (M - r) := by rw [hG2] at e2; linarith
      exact le_of_mul_le_mul_left e3 hG
    apply natsub_cast_le
    push_cast [natCast_div'] at hA ⊢
    linarith
  · rw [zloN_eq_t hle]
    have hB : ((G2 - yh : ℕ) : ℤ) / ((2 * h : ℕ) : ℤ) ≤ (M - r) / p := by
      rw [Nat.cast_sub hle]; push_cast
      apply ediv_mono_cross (by linarith) hp
      have hle' : (yh : ℤ) ≤ G2 := by exact_mod_cast hle
      have e1 : (2 * G - (yh : ℤ)) * (G * p) ≤ (2 * G - yh) * (h * M) :=
        mul_le_mul_of_nonneg_left hh (by linarith)
      have e2 : (h : ℤ) * (2 * G * r) ≤ h * (yh * M) := mul_le_mul_of_nonneg_left hyh (by positivity)
      have e3 : G * ((2 * G - yh) * p) ≤ G * ((M - r) * (2 * h)) := by linarith
      rw [hG2]
      exact le_of_mul_le_mul_left e3 hG
    apply le_max_of_le_right
    push_cast [natCast_div'] at hA hB ⊢
    linarith

theorem phiN_eq1 {l h yl yh a2 : ℕ} (h1 : yl + l + 1 ≤ a2) :
    phiN l h yl yh a2 = (a2 - yl - l - 1) / (2 * l) + (a2 + yh + l - 1) / (2 * l) + 1 := by
  simp [phiN, Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le (by omega : yl ≤ a2)]

theorem phiN_eq2 {l h yl yh a2 : ℕ} (h1 : yl ≤ a2) (h2 : a2 < yl + l + 1) :
    phiN l h yl yh a2 = (a2 + yh + l - 1) / (2 * l) + 1 - (yl + 3 * l - a2) / (2 * l) := by
  have : Nat.ble (yl + l + 1) a2 = false := by
    cases hc : Nat.ble (yl + l + 1) a2
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
  simp [phiN, Nat.ble_eq_true_of_le h1, this]

theorem phiN_eq3 {l h yl yh a2 : ℕ} (h1 : a2 < yl) :
    phiN l h yl yh a2 = (a2 + yh + l - 1) / (2 * l) + 1 - (yl + 3 * h - a2) / (2 * h) := by
  have : Nat.ble yl a2 = false := by
    cases hc : Nat.ble yl a2
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
  simp [phiN, this]

theorem phiN_ge {a : ℤ} {a2 : ℕ} (hG : 0 < G) (hM : 0 < M) (hp : 0 < p) (_hr : 0 ≤ r) (hl0 : 0 < l)
    (hl : (l : ℤ) * M < G * p) (hh : G * p ≤ (h : ℤ) * M)
    (hyl : (yl : ℤ) * M ≤ 2 * G * r) (hyh : 2 * G * r ≤ (yh : ℤ) * M)
    (ha : (a2 : ℤ) * M = 2 * a * G) :
    max 0 ((2 * a - 1 - 2 * r - p) / (2 * p) + (2 * a - 1 + 2 * r + p) / (2 * p) + 1) ≤
      (phiN l h yl yh a2 : ℤ) := by
  have h2p : (0 : ℤ) < 2 * p := by linarith
  have hl0' : (0 : ℤ) < l := by exact_mod_cast hl0
  have hGp : (0 : ℤ) < G * p := mul_pos hG hp
  set q1 := (2 * a - 1 - 2 * r - p) / (2 * p) with hq1
  set q2 := (2 * a - 1 + 2 * r + p) / (2 * p) with hq2
  have hq1m : q1 * (2 * p) ≤ 2 * a - 1 - 2 * r - p := Int.ediv_mul_le _ h2p.ne'
  have hq2m : q2 * (2 * p) ≤ 2 * a - 1 + 2 * r + p := Int.ediv_mul_le _ h2p.ne'
  have hGr : G * (2 * r) ≥ yl * M := by linarith
  -- second term
  set t2 := (a2 + yh + l - 1) / (2 * l) with ht2
  have hT2 : q2 ≤ t2 := by
    have e : ((a2 + yh + l - 1 : ℕ) : ℤ) = a2 + yh + l - 1 := by omega
    have e2 : ((2 * l : ℕ) : ℤ) = 2 * l := by push_cast; ring
    rw [ht2, natCast_div', e, e2, le_ediv_iff (by linarith)]
    by_cases hq : q2 ≤ 0
    · have : q2 * (2 * l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq (by linarith)
      have : (0 : ℤ) ≤ a2 + yh := by positivity
      linarith
    · push Not at hq
      have e1 : (2 * q2 - 1) * p ≤ 2 * a - 1 + 2 * r := by linarith
      have e2 : (2 * q2 - 1) * p * G ≤ (2 * a - 1 + 2 * r) * G := mul_le_mul_of_nonneg_right e1 hG.le
      have e3 : (2 * q2 - 1) * (l * M) < (2 * q2 - 1) * (G * p) :=
        mul_lt_mul_of_pos_left hl (by linarith)
      have e4 : (yh : ℤ) * M ≥ G * (2 * r) := by linarith
      have e5 : (2 * q2 - 1) * l * M < (a2 + yh) * M := by linarith
      have e6 : (2 * q2 - 1) * l < a2 + yh := lt_of_mul_lt_mul_right e5 hM.le
      linarith
  -- first term, general facts
  have hP1 : (2 * q1 + 1) * (G * p) < ((a2 : ℤ) - yl) * M := by
    have e1 : (2 * q1 + 1) * p ≤ 2 * a - 1 - 2 * r := by linarith
    have e2 : (2 * q1 + 1) * p * G ≤ (2 * a - 1 - 2 * r) * G := mul_le_mul_of_nonneg_right e1 hG.le
    linarith
  rcases Nat.lt_or_ge yl (a2 + 1) with hle | hlt
  · have hle : yl ≤ a2 := by omega
    have hgen : (2 * q1 + 1) * l < (a2 : ℤ) - yl ∨ q1 < 0 := by
      by_cases hq : q1 < 0
      · exact Or.inr hq
      · left; push Not at hq
        have e3 : (2 * q1 + 1) * (l * M) < (2 * q1 + 1) * (G * p) :=
          mul_lt_mul_of_pos_left hl (by linarith)
        have : (2 * q1 + 1) * l * M < ((a2 : ℤ) - yl) * M := by linarith
        exact lt_of_mul_lt_mul_right this hM.le
    rcases Nat.lt_or_ge a2 (yl + l + 1) with hlt2 | hle2
    · rw [phiN_eq2 hle hlt2]
      have hq1n : q1 ≤ -1 := by
        rcases hgen with hg | hg
        · by_contra hc; push Not at hc
          have h1 : (a2 : ℤ) - yl ≤ l := by omega
          have h2 : (2 * q1 + 1) * l ≥ 1 * l := mul_le_mul_of_nonneg_right (by linarith) hl0'.le
          linarith
        · linarith
      have ht1 : (yl + 3 * l - a2) / (2 * l) ≤ 1 := by
        have : (yl + 3 * l - a2) / (2 * l) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      apply max_le (by positivity)
      have : ((t2 + 1 - (yl + 3 * l - a2) / (2 * l) : ℕ) : ℤ) ≥ t2 := by
        have : t2 ≤ t2 + 1 - (yl + 3 * l - a2) / (2 * l) := by omega
        exact_mod_cast this
      linarith
    · rw [phiN_eq1 hle2]
      have hT1 : q1 ≤ ((a2 - yl - l - 1) / (2 * l) : ℕ) := by
        have e : ((a2 - yl - l - 1 : ℕ) : ℤ) = a2 - yl - l - 1 := by omega
        have e2 : ((2 * l : ℕ) : ℤ) = 2 * l := by push_cast; ring
        rw [natCast_div', e, e2, le_ediv_iff (by linarith)]
        have hpos : (0 : ℤ) ≤ a2 - yl - l - 1 := by omega
        rcases hgen with hg | hg
        · linarith
        · have : q1 * (2 * l) < 0 := mul_neg_of_neg_of_pos hg (by linarith)
          linarith
      apply max_le (by positivity)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith
  · -- a2 < yl : u = h
    have hlt : a2 < yl := by omega
    rw [phiN_eq3 hlt]
    have hneg : 2 * q1 + 1 < 0 := by
      by_contra hc; push Not at hc
      have h1 : (0 : ℤ) ≤ (2 * q1 + 1) * (G * p) := mul_nonneg hc hGp.le
      have h2 : (a2 : ℤ) < yl := by exact_mod_cast hlt
      have h3 : ((a2 : ℤ) - yl) * M < 0 := mul_neg_of_neg_of_pos (by linarith) hM
      linarith
    have e3 : (2 * q1 + 1) * (h * M) ≤ (2 * q1 + 1) * (G * p) :=
      mul_le_mul_of_nonpos_left hh hneg.le
    have e4 : (2 * q1 + 1) * h < (a2 : ℤ) - yl := by
      have : (2 * q1 + 1) * h * M < ((a2 : ℤ) - yl) * M := by linarith
      exact lt_of_mul_lt_mul_right this hM.le
    set t1 := (yl + 3 * h - a2) / (2 * h) with ht1
    have hh0 : 0 < h := by
      by_contra hc
      have : h = 0 := by omega
      rw [this] at e4; push_cast at e4; omega
    have hT1 : q1 ≤ -(t1 : ℤ) := by
      have hm : t1 * (2 * h) ≤ yl + 3 * h - a2 := Nat.div_mul_le_self _ _
      have hm' : (t1 : ℤ) * (2 * h) ≤ yl + 3 * h - a2 := by
        have e : ((yl + 3 * h - a2 : ℕ) : ℤ) = yl + 3 * h - a2 := by omega
        rw [← e]; exact_mod_cast hm
      have h2h : (0 : ℤ) < 2 * h := by positivity
      have : ((t1 : ℤ) + q1) * (2 * h) < 1 * (2 * h) := by linarith
      have : (t1 : ℤ) + q1 < 1 := lt_of_mul_lt_mul_right this h2h.le
      linarith
    apply max_le (by positivity)
    have hc := natsub_cast_le (t2 + 1) t1 ((t2 : ℤ) + 1 - t1) (by push_cast; linarith)
    by_cases hab : t1 ≤ t2 + 1
    · rw [Nat.cast_sub hab]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have : (t1 : ℤ) ≥ t2 + 2 := by exact_mod_cast (by omega : t1 ≥ t2 + 2)
      push_cast
      linarith

end Box

structure InBox (n p r l h yl yh : ℕ) : Prop where
  hn : 1 ≤ n
  hp : p.Prime
  hp2 : p ≠ 2
  hl0 : 0 < l
  hl : (l : ℤ) * (bN n : ℤ) < 100000000 * p
  hh : 100000000 * (p : ℤ) ≤ (h : ℤ) * (bN n : ℤ)
  hyl : (yl : ℤ) * (bN n : ℤ) ≤ 2 * 100000000 * r
  hyh : 2 * 100000000 * (r : ℤ) ≤ (yh : ℤ) * (bN n : ℤ)

theorem bN_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℤ) < (bN n : ℤ) := by
  unfold bN; push_cast; omega

theorem zlo_box {n p r l h yl yh : ℕ} (B : InBox n p r l h yl yh) :
    (zloN 200000000 l h yl yh : ℤ) ≤ Zc p n r := by
  have hp : (0 : ℤ) < p := by exact_mod_cast B.hp.pos
  have h1 := zloN_le (G := 100000000) (G2 := 200000000) (l := l) (h := h) (yl := yl) (yh := yh)
    (by norm_num) (by norm_num) (bN_pos B.hn) hp (by positivity) B.hl0 B.hl B.hh B.hyl B.hyh
  have h2 := Zc_ge p n r B.hp.pos
  exact h1.trans (max_le (by positivity) h2)

theorem pole_box {n p r l h yl yh : ℕ} (B : InBox n p r l h yl yh) (A : ℕ) :
    (poleCount p (A * n) r : ℤ) ≤ phiN l h yl yh (2 * (A * 100000)) := by
  have hp : (0 : ℤ) < p := by exact_mod_cast B.hp.pos
  refine (poleCount_le p (A * n) r B.hp B.hp2).trans ?_
  have := phiN_ge (G := 100000000) (a := ((A * n : ℕ) : ℤ)) (a2 := 2 * (A * 100000)) (l := l) (h := h)
    (yl := yl) (yh := yh) (by norm_num) (bN_pos B.hn) hp (by positivity) B.hl0 B.hl B.hh B.hyl B.hyh
    (by unfold bN; push_cast; ring)
  simpa using this

theorem Pc_box {n p r l h yl yh : ℕ} (B : InBox n p r l h yl yh) :
    (Pc p n r : ℤ) ≤ capN l h yl yh famsT := by
  have f := pole_box B
  have f1 := f 557
  have f2 := f 556
  have f3 := f 555
  have f4 := f 554
  have f5 := f 550
  have f6 := f 545
  have f7 := f 538
  have f8 := f 531
  have f9 := f 524
  have f10 := f 518
  have f11 := f 512
  have f12 := f 508
  have f13 := f 504
  have f14 := f 499
  have f15 := f 495
  have f16 := f 489
  have f17 := f 481
  have f18 := f 472
  have f19 := f 462
  have f20 := f 453
  have f21 := f 443
  norm_num at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  simp only [Pc, aN, Fin.sum_univ_succ, Fin.sum_univ_zero, profileA, capN, famsT, fn_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  linarith

theorem nodes_box {n p r l h yl yh : ℕ} (B : InBox n p r l h yl yh) :
    nodes p n r ≤ phiN l h yl yh 111400000 := by
  have := pole_box B 557
  norm_num at this
  unfold nodes aN
  simp only [profileA, Matrix.cons_val_zero]
  exact_mod_cast this

theorem nuP_cell {n p l h : ℕ} (hp : p.Prime) (hl0 : 0 < l)
    (hl : (l : ℤ) * (bN n : ℤ) < 100000000 * p) (hh : 100000000 * (p : ℤ) ≤ (h : ℤ) * (bN n : ℤ))
    (hMG : 100000000 ≤ bN n) :
    (nuPos h famsT : ℤ) - 5 * ((200000000 / l : ℕ) : ℤ) ≤ nuP p n := by
  have hp0 := hp.pos
  have hlN : l * bN n < 100000000 * p := by exact_mod_cast hl
  have hhN : 100000000 * p ≤ h * bN n := by exact_mod_cast hh
  have term : ∀ A : ℕ, 2 * (A * 100000) / h ≤ 2 * (A * n) / p := by
    intro A
    rw [Nat.le_div_iff_mul_le hp0]
    set q := 2 * (A * 100000) / h
    have e1 : q * h ≤ 2 * (A * 100000) := Nat.div_mul_le_self _ _
    have e2 : 100000000 * (q * p) ≤ q * (h * bN n) := by
      calc 100000000 * (q * p) = q * (100000000 * p) := by ring
        _ ≤ q * (h * bN n) := Nat.mul_le_mul_left _ hhN
    have e3 : q * (h * bN n) ≤ 2 * (A * 100000) * bN n := by
      calc q * (h * bN n) = (q * h) * bN n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ e1
    have e4 : 2 * (A * 100000) * bN n = 100000000 * (2 * (A * n)) := by unfold bN; ring
    have : 100000000 * (q * p) ≤ 100000000 * (2 * (A * n)) := by omega
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have neg : (2 * bN n + 1) / p ≤ 200000000 / l := by
    set k := 200000000 / l
    have hk : 200000000 < k * l + l := Nat.lt_div_mul_add hl0
    have e1 : 100000000 * ((k + 1) * p) > (k + 1) * (l * bN n) := by
      calc 100000000 * ((k + 1) * p) = (k + 1) * (100000000 * p) := by ring
        _ > (k + 1) * (l * bN n) := Nat.mul_lt_mul_of_pos_left hlN (Nat.succ_pos k)
    have hk' : 200000001 ≤ k * l + l := hk
    have e2 : (k + 1) * (l * bN n) ≥ 200000001 * bN n := by
      calc (k + 1) * (l * bN n) = (k * l + l) * bN n := by ring
        _ ≥ 200000001 * bN n := Nat.mul_le_mul_right (bN n) hk'
    have e3 : 2 * bN n + 1 < (k + 1) * p := by
      by_contra hc; push Not at hc
      have : 100000000 * ((k + 1) * p) ≤ 100000000 * (2 * bN n + 1) := Nat.mul_le_mul_left _ hc
      omega
    have := (Nat.div_lt_iff_lt_mul hp0).mpr e3
    omega
  have t := term
  have t1 := t 557
  have t2 := t 556
  have t3 := t 555
  have t4 := t 554
  have t5 := t 550
  have t6 := t 545
  have t7 := t 538
  have t8 := t 531
  have t9 := t 524
  have t10 := t 518
  have t11 := t 512
  have t12 := t 508
  have t13 := t 504
  have t14 := t 499
  have t15 := t 495
  have t16 := t 489
  have t17 := t 481
  have t18 := t 472
  have t19 := t 462
  have t20 := t 453
  have t21 := t 443
  norm_num at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  simp only [nuP, aN, Fin.sum_univ_succ, Fin.sum_univ_zero, profileA, nuPos, famsT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  have negZ : (((2 * bN n + 1) / p : ℕ) : ℤ) ≤ ((200000000 / l : ℕ) : ℤ) := by exact_mod_cast neg
  push_cast at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 negZ ⊢
  have c1 : ((111400000 / h : ℕ) : ℤ) ≤ ((2 * (557 * n) / p : ℕ) : ℤ) := by exact_mod_cast t1
  linarith [(by exact_mod_cast t1 : ((111400000 / h : ℕ) : ℤ) ≤ ((2 * (557 * n) / p : ℕ) : ℤ))]

theorem qmaxN_ge (dP dN lo hi : ℕ) (m : ℤ) (h1 : (lo : ℤ) ≤ m) (h2 : m ≤ hi) :
    ((dP : ℤ) - dN) * m - m ^ 2 ≤ qmaxN dP dN lo hi := by
  have hm0 : (0 : ℤ) ≤ m := le_trans (by positivity) h1
  unfold qmaxN
  rcases Nat.lt_or_ge dN dP with hlt | hle
  · have hb : Nat.ble dP dN = false := by
      cases hc : Nat.ble dP dN
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
    simp only [hb, Bool.cond_false, fn_eq]
    set D := dP - dN with hD
    have hDc : (D : ℤ) = dP - dN := by omega
    rw [← hDc]
    rcases Nat.lt_or_ge D (2 * hi) with h3 | h3
    · have hb3 : Nat.ble (2 * hi) D = false := by
        cases hc : Nat.ble (2 * hi) D
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
      simp only [hb3, Bool.cond_false]
      rcases Nat.lt_or_ge (2 * lo) D with h4 | h4
      · have hb4 : Nat.ble D (2 * lo) = false := by
          cases hc : Nat.ble D (2 * lo)
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
        simp only [hb4, Bool.cond_false]
        rw [natCast_div']
        push_cast
        rw [le_ediv_iff (by norm_num)]
        nlinarith [sq_nonneg ((D : ℤ) - 2 * m)]
      · simp only [Nat.ble_eq_true_of_le h4, Bool.cond_true]
        have : (D : ℤ) * m - m ^ 2 ≤ D * lo - lo * lo := by
          have h4' : (D : ℤ) ≤ 2 * lo := by exact_mod_cast h4
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℤ) ≤ m + lo - D)]
        by_cases hab : lo * lo ≤ D * lo
        · rw [Nat.cast_sub hab]; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le (by omega)]
          have : (D : ℤ) * lo < lo * lo := by exact_mod_cast (by omega : D * lo < lo * lo)
          push_cast; linarith
    · simp only [Nat.ble_eq_true_of_le h3, Bool.cond_true]
      have h3' : (2 * hi : ℤ) ≤ D := by exact_mod_cast h3
      have hab : hi * hi ≤ D * hi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.cast_sub hab]; push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℤ) ≤ D - hi - m)]
  · simp only [Nat.ble_eq_true_of_le hle, Bool.cond_true]
    have : ((dP : ℤ) - dN) ≤ 0 := by omega
    push_cast
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this hm0]

theorem qmaxN_nonneg (dP dN lo hi : ℕ) : (0 : ℤ) ≤ qmaxN dP dN lo hi := by positivity

theorem Hdual_le_hboxN (p n r : ℕ) (T : ℤ) (TP TN nP nN Z cap : ℕ) (good : Bool)
    (hT : T = (TP : ℤ) - TN) (hnu : (nP : ℤ) - nN ≤ nuP p n) (hZ : (Z : ℤ) ≤ Zc p n r)
    (hcap : Pc p n r ≤ cap) (hgood : good = true → nodes p n r ≤ 1) :
    Hdual p n r T ≤ hboxN TP TN nP nN Z cap good := by
  unfold Hdual
  apply Finset.sup'_le
  intro m hm
  have hmP : m ≤ Pc p n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmc : (m : ℤ) ≤ cap := by exact_mod_cast hmP.trans hcap
  have hm0 : (0 : ℤ) ≤ m := by positivity
  set lam := lamC p n r with hlam
  have hlam0 : (nP : ℤ) - nN + 5 * Z - cap ≤ lam := by
    have : (Pc p n r : ℤ) ≤ cap := by exact_mod_cast hcap
    simp only [hlam, lamC]; linarith
  have hlm : ((nP : ℤ) - nN + 5 * Z - cap) * m ≤ lam * m := mul_le_mul_of_nonneg_right hlam0 hm0
  have hnm : ((nP : ℤ) - nN) * m ≤ nuP p n * m := mul_le_mul_of_nonneg_right hnu hm0
  -- the generic lower bound g ≥ m² + (λ − 3) m
  have gbad : (m : ℤ) ^ 2 + (lam - 5) * m ≤ gCost p n r m := by
    unfold gCost
    split_ifs
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_refl _
  cases good
  · simp only [hboxN, Bool.cond_false]
    have := qmaxN_ge (TP + nN + cap + 5) (TN + nP + 5 * Z) 0 cap m (by simp) hmc
    push_cast at this
    rw [hT]
    nlinarith
  · have hnd := hgood rfl
    have ggood : (m : ℤ) ^ 2 + lam * m ≤ gCost p n r m ∧ nuP p n * m ≤ gCost p n r m := by
      unfold gCost
      rw [ite_eq_left hnd]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    simp only [hboxN, Bool.cond_true, fn_eq]
    set s0 := cap - 5 * Z with hs0
    rcases le_or_gt (m : ℤ) s0 with hms | hms
    · -- flat part
      have hle : T * m - gCost p n r m ≤ ((TP : ℤ) + nN - (TN + nP)) * m := by
        rw [hT]; nlinarith [ggood.2]
      apply le_trans hle
      rcases Nat.lt_or_ge (TP + nN) (TN + nP) with hlt | hge
      · have : ((TP : ℤ) + nN - (TN + nP)) * m ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg _ hm0
          have : (TP : ℤ) + nN < TN + nP := by exact_mod_cast hlt
          linarith
        exact this.trans (by push_cast; positivity)
      · simp only [Nat.ble_eq_true_of_le hge, Bool.cond_true]
        have e : (((TP + nN - (TN + nP)) * s0 : ℕ) : ℤ) = ((TP : ℤ) + nN - (TN + nP)) * s0 := by
          push_cast [Nat.cast_sub hge]; ring
        have hpos : (0 : ℤ) ≤ (TP : ℤ) + nN - (TN + nP) := by
          have : (TN + nP : ℤ) ≤ TP + nN := by exact_mod_cast hge
          linarith
        calc ((TP : ℤ) + nN - (TN + nP)) * m ≤ ((TP : ℤ) + nN - (TN + nP)) * s0 :=
              mul_le_mul_of_nonneg_left hms hpos
          _ = (((TP + nN - (TN + nP)) * s0 : ℕ) : ℤ) := e.symm
          _ ≤ _ := by exact_mod_cast le_max_left _ _
    · -- quadratic part
      have hs0le : (s0 : ℤ) ≤ m := hms.le
      have := qmaxN_ge (TP + nN + cap) (TN + nP + 5 * Z) s0 cap m hs0le hmc
      have hle : T * m - gCost p n r m ≤
          (((TP + nN + cap : ℕ) : ℤ) - ((TN + nP + 5 * Z : ℕ) : ℤ)) * m - m ^ 2 := by
        push_cast; rw [hT]; nlinarith [ggood.1]
      apply le_trans (hle.trans this)
      exact_mod_cast le_max_right _ _

end Beta38.Arith.GL
