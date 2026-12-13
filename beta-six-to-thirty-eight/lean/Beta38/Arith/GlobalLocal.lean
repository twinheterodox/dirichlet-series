module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalLocal.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalSum

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Finset

theorem Hdual_nonneg (p n r : ℕ) (T : ℤ) : 0 ≤ Hdual p n r T := by
  unfold Hdual
  have h0 : (0 : ℕ) ∈ Finset.range (Pc p n r + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  refine le_trans ?_ (Finset.le_sup' (fun m : ℕ => T * m - gCost p n r m) h0)
  simp [gCost]

theorem box_price {n p r l h a b TP TN : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) (hl0 : 0 < l)
    (hl : (l : ℤ) * (bN n : ℤ) < 100000000 * p) (hh : 100000000 * (p : ℤ) ≤ (h : ℤ) * (bN n : ℤ))
    (hMG : 100000000 ≤ bN n)
    (ha : a * bN n < 200000000 * r) (hb : 200000000 * r ≤ b * bN n) :
    Hdual p n r ((TP : ℤ) - TN) ≤
      boxH l h TP TN (nuPos h famsT) (5 * (200000000 / l)) a b := by
  have B : InBox n p r l h a b :=
    { hn := hn, hp := hp, hp2 := hp2, hl0 := hl0, hl := hl, hh := hh
      hyl := by
        have : ((a * bN n : ℕ) : ℤ) ≤ ((200000000 * r : ℕ) : ℤ) := by exact_mod_cast ha.le
        push_cast at this; linarith
      hyh := by
        have : ((200000000 * r : ℕ) : ℤ) ≤ ((b * bN n : ℕ) : ℤ) := by exact_mod_cast hb
        push_cast at this; linarith }
  simp only [boxH, fn_eq]
  apply Hdual_le_hboxN p n r _ TP TN _ _ _ _ _ rfl
  · have := nuP_cell hp hl0 hl hh hMG
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact this
  · exact zlo_box B
  · have := Pc_box B
    exact_mod_cast this
  · intro hg
    exact (nodes_box B).trans (Nat.le_of_ble_eq_true hg)

theorem cell_bound (hL : LocalProp) (z : Fin 17 → ℚ) {l h TP TN c P N : ℕ} (hl0 : 0 < l)
    (hc : lnum l h TP TN c = some (P, N)) :
    ∃ (C : ℝ) (N₁ : ℕ), ∀ n : ℕ, N₁ ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 →
      (l : ℤ) * bN n < 100000000 * p → 100000000 * (p : ℤ) ≤ h * bN n →
      ∀ rows cols : Fin (Kn n) ↪ Fin (Nn n), ((ratMat n z).submatrix rows cols).det ≠ 0 →
        (bN n : ℝ) * ((P : ℝ) - N) / 200000000 - C ≤
          (padicValRat p ((ratMat n z).submatrix rows cols).det : ℝ) := by
  simp only [lnum, fn_eq] at hc
  set j0 := 940000000 / l with hj0
  set bh := boxH l h TP TN (nuPos h famsT) (5 * (200000000 / l)) with hbh
  cases hb : bsum bh h (0 :: unpack h 120 c) with
  | none => rw [hb] at hc; exact absurd hc (by simp)
  | some s =>
  rw [hb] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨hP, hN⟩ := hc
  obtain ⟨C₀, N₀, hC⟩ := hL z ((l : ℝ) / 100000000) (by positivity)
  set T : ℤ := (TP : ℤ) - TN with hT
  refine ⟨10 * T + C₀ T + bcnt bh (0 :: unpack h 120 c), max N₀ 100000000000000, ?_⟩
  intro n hn p hp hp2 hlp hhp rows cols hdet
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hnb : 100000000000000 ≤ n := le_of_max_le_right hn
  have hbN : (bN n : ℤ) = 1000 * n := by unfold bN; push_cast; ring
  have hlpN : l * bN n < 100000000 * p := by exact_mod_cast hlp
  have hhpN : 100000000 * p ≤ h * bN n := by exact_mod_cast hhp
  have hMG : 100000000 ≤ bN n := by unfold bN; omega
  -- Lemma 5
  have hloc := hC n hn0 p hp hp2 (by
    have : ((l : ℝ) * (1000 * n)) < 100000000 * p := by
      have := hlp; rw [hbN] at this; exact_mod_cast this
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
    linarith) T rows cols hdet
  -- class prices
  have hH := bsum_bound bh h 200000000 (bN n) (by norm_num) (fun r => Hdual p n r T)
    (fun r => Hdual_nonneg p n r T) (unpack h 120 c) 0 s hb (Finset.Icc 1 ((p - 1) / 2))
    (by
      intro r hr
      rw [Finset.mem_Icc] at hr
      constructor
      · simp; omega
      · have : 2 * r < p := by omega
        have : 200000000 * r < 100000000 * p := by omega
        omega)
    (by
      intro r _ a b ha hb'
      exact box_price (by omega) hp hp2 hl0 hlp hhp hMG ha hb')
  -- factorial charge
  have hpp : 2 * Nn n < p * p := by
    have h1 : n < 100000 * p := by
      have : 1000 * n ≤ l * bN n := by unfold bN; nlinarith
      omega
    have h2 : n * n < (100000 * p) * (100000 * p) := Nat.mul_self_lt_mul_self h1
    have h3 : 100000000000000 * n ≤ n * n := Nat.mul_le_mul_right n hnb
    unfold Nn
    nlinarith
  have hF := factCharge_le p n l hp hl0 hlpN hpp rows cols
  -- combine
  have hK : (Kn n : ℝ) = 4700 * n - 10 := by
    unfold Kn
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hH' : (200000000 : ℝ) * ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (Hdual p n r T : ℝ) ≤
      (s : ℝ) * (bN n : ℝ) + 200000000 * (bcnt bh (0 :: unpack h 120 c) : ℝ) := by
    exact_mod_cast hH
  have hF' : (200000000 : ℝ) * (factCharge p n rows cols : ℝ) ≤
      (bN n : ℝ) * (2 * 940000000 * (j0 : ℝ) - l * j0 * (j0 + 1)) := by
    exact_mod_cast hF
  have hbNr : (bN n : ℝ) = 1000 * n := by exact_mod_cast hbN
  have hTr : (T : ℝ) = (TP : ℝ) - TN := by rw [hT]; push_cast; ring
  rw [hK] at hloc
  rw [← hP, ← hN]
  push_cast
  rw [hbNr] at hH' hF' ⊢
  rw [hTr] at hloc ⊢
  nlinarith

end Beta38.Arith.GL
