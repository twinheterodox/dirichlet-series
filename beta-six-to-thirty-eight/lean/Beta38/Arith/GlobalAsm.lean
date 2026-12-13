module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalAsm.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalLocal
public import BetaIrrational.PNT.PrimeSums

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Finset Filter BetaIrr.PNT
open scoped Chebyshev

def LowerOn (z : Fin 17 → ℚ) (lo hi : ℕ) (Q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n),
    ((ratMat n z).submatrix rows cols).det ≠ 0 →
      (1000 * (n : ℝ)) ^ 2 * Q - η * (1000 * (n : ℝ)) ^ 2 ≤
        primeSum (fun p => (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ))
          ((n : ℝ) * lo / 100000) ((n : ℝ) * hi / 100000)

theorem lower_mono {z : Fin 17 → ℚ} {lo hi : ℕ} {Q Q' : ℝ} (hQ : Q' ≤ Q) (h : LowerOn z lo hi Q) :
    LowerOn z lo hi Q' := by
  intro η hη
  filter_upwards [h η hη] with n hn rows cols hdet
  have := hn rows cols hdet
  have : (1000 * (n : ℝ)) ^ 2 * Q' ≤ (1000 * (n : ℝ)) ^ 2 * Q :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  linarith

theorem lower_self (z : Fin 17 → ℚ) (l : ℕ) : LowerOn z l l 0 := by
  intro η hη
  filter_upwards with n rows cols _
  rw [primeSum_self]
  have : 0 ≤ η * (1000 * (n : ℝ)) ^ 2 := by positivity
  linarith

theorem lower_add {z : Fin 17 → ℚ} {a b c : ℕ} {Q1 Q2 : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : LowerOn z a b Q1) (h2 : LowerOn z b c Q2) : LowerOn z a c (Q1 + Q2) := by
  intro η hη
  filter_upwards [h1 (η / 2) (by positivity), h2 (η / 2) (by positivity)] with n hn1 hn2 rows cols hdet
  have e1 := hn1 rows cols hdet
  have e2 := hn2 rows cols hdet
  have hab' : (n : ℝ) * a / 100000 ≤ (n : ℝ) * b / 100000 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have hbc' : (n : ℝ) * b / 100000 ≤ (n : ℝ) * c / 100000 := by
    have : (b : ℝ) ≤ c := by exact_mod_cast hbc
    gcongr
  rw [← primeSum_add _ (by positivity) hab' hbc']
  linarith

theorem cell_lower (hL : LocalProp) (z : Fin 17 → ℚ) {l h TP TN c P N : ℕ} (hl0 : 0 < l) (hlh : l < h)
    (hc : lnum l h TP TN c = some (P, N)) :
    LowerOn z l h (((P : ℝ) - N) * ((h : ℝ) - l) / 20000000000000000) := by
  intro η hη
  obtain ⟨C, N₁, hC⟩ := cell_bound hL z hl0 hc
  set Lc : ℝ := ((P : ℝ) - N) / 200000000 with hLc
  have hden : (0 : ℝ) < 2 * (1000 * |Lc| + 1) := by positivity
  set δ : ℝ := η * 1000000 / (2 * (1000 * |Lc| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hlh' : (l : ℝ) < h := by exact_mod_cast hlh
  have hh' : (0 : ℝ) < h := hl'.trans hlh'
  have hpnt := eventually_abs_primeSum_interval_sub_le (a := 100000 / (h : ℝ)) (b := 100000 / (l : ℝ))
    (by positivity) (div_lt_div_of_pos_left (by norm_num) hl' hlh') hδ
  set R : ℝ := (|C| * δ + |C| * ((h : ℝ) - l) / 100000) * 2 / (η * 1000000) with hR
  filter_upwards [hpnt, eventually_ge_atTop N₁, eventually_ge_atTop (⌈R⌉₊ + 300000)] with n hn1 hn2 hn3
  intro rows cols hdet
  set v : ℕ → ℝ := fun p => (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) with hv
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnR : R ≤ n := by
    have := Nat.le_ceil R
    have : ((⌈R⌉₊ + 300000 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn3
    push_cast at this
    linarith
  have hn3' : (300000 : ℝ) ≤ n := by
    have : ((⌈R⌉₊ + 300000 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn3
    push_cast at this
    have := Nat.cast_nonneg (α := ℝ) ⌈R⌉₊
    linarith
  have e_lo : (n : ℝ) / (100000 / (l : ℝ)) = n * l / 100000 := by field_simp
  have e_hi : (n : ℝ) / (100000 / (h : ℝ)) = n * h / 100000 := by field_simp
  have e_mid : (n : ℝ) * (1 / (100000 / (h : ℝ)) - 1 / (100000 / (l : ℝ))) = n * ((h : ℝ) - l) / 100000 := by
    field_simp
  rw [e_lo, e_hi, e_mid] at hn1
  have hlo0 : (0 : ℝ) ≤ n * l / 100000 := by positivity
  have hlohi : (n : ℝ) * l / 100000 ≤ n * h / 100000 := by gcongr
  -- pointwise bound
  set w : ℝ := 1000 * n * Lc - C with hw
  have hmono : primeSum (fun _ => w) ((n : ℝ) * l / 100000) ((n : ℝ) * h / 100000) ≤
      primeSum v ((n : ℝ) * l / 100000) ((n : ℝ) * h / 100000) := by
    apply primeSum_mono (by positivity)
    intro p hp hlo hhi
    have hlpZ : (l : ℤ) * bN n < 100000000 * p := by
      have : (l : ℝ) * (1000 * n) < 100000000 * p := by linarith
      have e : ((l : ℤ) * bN n : ℤ) = ((l * (1000 * n) : ℕ) : ℤ) := by unfold bN; push_cast; ring
      rw [e]
      have : ((l * (1000 * n) : ℕ) : ℝ) < ((100000000 * p : ℕ) : ℝ) := by push_cast; linarith
      have := (Nat.cast_lt (α := ℝ)).mp this
      exact_mod_cast this
    have hhpZ : 100000000 * (p : ℤ) ≤ h * bN n := by
      have e : ((h : ℤ) * bN n : ℤ) = ((h * (1000 * n) : ℕ) : ℤ) := by unfold bN; push_cast; ring
      rw [e]
      have : ((100000000 * p : ℕ) : ℝ) ≤ ((h * (1000 * n) : ℕ) : ℝ) := by push_cast; linarith
      have := (Nat.cast_le (α := ℝ)).mp this
      exact_mod_cast this
    have hp2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hlo
      have : (300000 : ℝ) * 1 ≤ n * l := mul_le_mul hn3' (by exact_mod_cast hl0) (by norm_num) hn0
      push_cast at hlo
      linarith
    have := hC n hn2 p hp hp2 hlpZ hhpZ rows cols hdet
    have hbN : (bN n : ℝ) = 1000 * n := by unfold bN; push_cast; ring
    rw [hbN] at this
    simp only [hw, hLc]
    linarith
  rw [primeSum_const _ hlo0 hlohi, ← primeSum_one hlo0 hlohi] at hmono
  set Θ := primeSum (fun _ => (1 : ℝ)) ((n : ℝ) * l / 100000) ((n : ℝ) * h / 100000) with hΘ
  set X : ℝ := n * ((h : ℝ) - l) / 100000 with hX
  -- w Θ ≥ w X − |w| δ n
  have k1 : w * X - |w| * (δ * n) ≤ w * Θ := by
    have a1 : -(|w| * |Θ - X|) ≤ w * (Θ - X) := by
      rw [← abs_mul]; exact neg_abs_le _
    have a2 : |w| * |Θ - X| ≤ |w| * (δ * n) := mul_le_mul_of_nonneg_left hn1 (abs_nonneg w)
    nlinarith
  have k2 : |w| ≤ 1000 * n * |Lc| + |C| := by
    calc |w| ≤ |1000 * n * Lc| + |C| := abs_sub _ _
      _ = 1000 * n * |Lc| + |C| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1000 * n)]
  have k3 : |w| * (δ * n) ≤ (1000 * n * |Lc| + |C|) * (δ * n) :=
    mul_le_mul_of_nonneg_right k2 (by positivity)
  have k4 : 1000 * |Lc| * δ ≤ η * 1000000 / 2 := by
    rw [hδdef]
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    have : 0 ≤ η * 1000000 := by positivity
    nlinarith [abs_nonneg Lc]
  have k5 : |C| * δ + |C| * ((h : ℝ) - l) / 100000 ≤ η * 1000000 / 2 * n := by
    have : R * (η * 1000000) / 2 = |C| * δ + |C| * ((h : ℝ) - l) / 100000 := by
      rw [hR]; field_simp
    rw [← this]
    have : 0 < η * 1000000 := by positivity
    nlinarith
  have k6 : -(|C| * X) ≤ -(C * X) := by
    have : C * X ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    linarith
  have hmain : w * X = (1000 * (n : ℝ)) ^ 2 * (((P : ℝ) - N) * ((h : ℝ) - l) / 20000000000000000) -
      C * X := by
    rw [hw, hX, hLc]; ring
  have k7 : (1000 * n * |Lc| + |C|) * (δ * n) + |C| * X ≤ η * (1000 * (n : ℝ)) ^ 2 := by
    have e : (1000 * n * |Lc| + |C|) * (δ * n) + |C| * X =
        (1000 * |Lc| * δ) * (n * n) + (|C| * δ + |C| * ((h : ℝ) - l) / 100000) * n := by
      rw [hX]; ring
    rw [e]
    have m1 : (1000 * |Lc| * δ) * (n * n) ≤ (η * 1000000 / 2) * (n * n) :=
      mul_le_mul_of_nonneg_right k4 (by positivity)
    have m2 : (|C| * δ + |C| * ((h : ℝ) - l) / 100000) * n ≤ (η * 1000000 / 2 * n) * n :=
      mul_le_mul_of_nonneg_right k5 hn0
    nlinarith
  linarith

theorem chunkSum_lower (hL : LocalProp) (z : Fin 17 → ℚ) :
    ∀ (cs : List (ℕ × ℤ × ℕ)) (l P N e : ℕ), chunkSum l cs = some (P, N, e) →
      l ≤ e ∧ LowerOn z l e (((P : ℝ) - N) / 20000000000000000) := by
  intro cs
  induction cs with
  | nil =>
    intro l P N e hcs
    simp only [chunkSum, Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl, rfl⟩ := hcs
    refine ⟨le_rfl, ?_⟩
    simpa using lower_self z l
  | cons x cs ih =>
    intro l P N e hcs
    obtain ⟨h, T, c⟩ := x
    simp only [chunkSum, fn_eq] at hcs
    cases h1 : Nat.blt 0 l <;> cases h2 : Nat.blt l h <;> simp only [h1, h2, Bool.and_false,
      Bool.and_true, Bool.cond_false, Bool.cond_true, reduceCtorEq] at hcs
    have hl0 : 0 < l := by simpa [Nat.blt_eq] using h1
    have hlh : l < h := by simpa [Nat.blt_eq] using h2
    cases h3 : chunkSum h cs with
    | none => simp [h3] at hcs
    | some t =>
    obtain ⟨sp, sn, e'⟩ := t
    cases h4 : lnum l h T.toNat (-T).toNat c with
    | none => simp [h3, h4] at hcs
    | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [h3, h4, Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl, rfl⟩ := hcs
    obtain ⟨hhe, hrest⟩ := ih h sp sn e' h3
    refine ⟨hlh.le.trans hhe, ?_⟩
    have hcell := cell_lower hL z hl0 hlh h4
    have := lower_add hlh.le hhe hcell hrest
    refine lower_mono (le_of_eq ?_) this
    push_cast [Nat.cast_sub hlh.le]
    ring

theorem chunk_lower (hL : LocalProp) (z : Fin 17 → ℚ) {l e SP SN : ℕ} {cs : List (ℕ × ℤ × ℕ)}
    (h : chunkOK l e SP SN cs = true) :
    l ≤ e ∧ LowerOn z l e (((SP : ℝ) - SN) / 20000000000000000) := by
  unfold chunkOK at h
  cases hcs : chunkSum l cs with
  | none => simp [hcs] at h
  | some t =>
  obtain ⟨P, N, e'⟩ := t
  simp only [hcs, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hle : SP + N ≤ P + SN := Nat.le_of_ble_eq_true h1
  have he : e' = e := Nat.eq_of_beq_eq_true h2
  subst he
  obtain ⟨hle', hlow⟩ := chunkSum_lower hL z cs l P N e' hcs
  refine ⟨hle', lower_mono ?_ hlow⟩
  have : ((SP + N : ℕ) : ℝ) ≤ ((P + SN : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at this
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

def ChainOK : ℕ → List (ℕ × ℕ × ℕ × List (ℕ × ℤ × ℕ)) → Prop
  | _, [] => True
  | l, (e, SP, SN, cs) :: rest => chunkOK l e SP SN cs = true ∧ ChainOK e rest

def chainEnd : ℕ → List (ℕ × ℕ × ℕ × List (ℕ × ℤ × ℕ)) → ℕ
  | l, [] => l
  | _, (e, _, _, _) :: rest => chainEnd e rest

def chainS : List (ℕ × ℕ × ℕ × List (ℕ × ℤ × ℕ)) → ℤ
  | [] => 0
  | (_, SP, SN, _) :: rest => (SP : ℤ) - SN + chainS rest

theorem chain_lower (hL : LocalProp) (z : Fin 17 → ℚ) :
    ∀ (ch : List (ℕ × ℕ × ℕ × List (ℕ × ℤ × ℕ))) (l : ℕ), ChainOK l ch →
      l ≤ chainEnd l ch ∧ LowerOn z l (chainEnd l ch) ((chainS ch : ℝ) / 20000000000000000) := by
  intro ch
  induction ch with
  | nil =>
    intro l _
    refine ⟨le_rfl, ?_⟩
    simpa [chainEnd, chainS] using lower_self z l
  | cons x rest ih =>
    intro l hch
    obtain ⟨e, SP, SN, cs⟩ := x
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨hle, hlow⟩ := chunk_lower hL z h1
    obtain ⟨hle2, hlow2⟩ := ih e h2
    refine ⟨hle.trans hle2, ?_⟩
    have := lower_add hle hle2 hlow hlow2
    refine lower_mono (le_of_eq ?_) this
    simp only [chainS]
    push_cast
    ring

end Beta38.Arith.GL
