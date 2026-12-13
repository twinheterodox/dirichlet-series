module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalH0.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalClassMinor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

theorem poleCount_zero_le (p : ℕ) (hp : p.Prime) (a : ℕ) : poleCount p a 0 ≤ 2 * a / p + 1 := by
  have := Fact.mk hp
  unfold poleCount
  have hsub : (Ico (-(a : ℤ)) a).filter (fun c : ℤ => 2 * c + 1 ≡ 2 * ((0 : ℕ) : ℤ) [ZMOD p]) ⊆
      (Ico (-(a : ℤ)) (-(a : ℤ) + ((2 * a : ℕ) : ℤ))).filter (fun c => (p : ℤ) ∣ c - (((p - 1) / 2 : ℕ) : ℤ)) := by
    intro c hc
    simp only [mem_filter, mem_Ico, Int.modEq_iff_dvd] at hc ⊢
    refine ⟨by push_cast; omega, ?_⟩
    have h1 : (p : ℤ) ∣ 2 * c + 1 := by have := hc.2.neg_right; simpa using this
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := h1
      omega
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hv : 2 * (((p - 1) / 2 : ℕ) : ℤ) = p - 1 := by omega
    have h2 : (p : ℤ) ∣ 2 * (c - (((p - 1) / 2 : ℕ) : ℤ)) := by
      have : 2 * (c - (((p - 1) / 2 : ℕ) : ℤ)) = (2 * c + 1) - p := by rw [mul_sub, hv]; ring
      rw [this]
      exact dvd_sub h1 (dvd_refl _)
    exact (dvd_two_mul_iff hp2 _).mp h2
  exact (card_le_card hsub).trans (count_dvd_bounds _ _ _ _ hp.pos).2

theorem h0Bound : H0BoundProp := by
  intro ε hε
  set Ps : ℝ := 34 * (1114 / (1000 * ε) + 1) with hPs
  refine ⟨fun T => Ps * (|(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps), ?_⟩
  intro n p hn hp hpε T
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < ε * (1000 * n) := by positivity
  have hp0 : (0 : ℝ) < p := lt_trans hpos hpε
  have hPs0 : 0 ≤ Ps := by positivity
  -- the capacity of class 0
  have hPc : (Pc p n 0 : ℝ) ≤ Ps := by
    have h1 : ∀ i, (poleCount p (aN n i) 0 : ℝ) ≤ 1114 / (1000 * ε) + 1 := by
      intro i
      have h2 := poleCount_zero_le p hp (aN n i)
      have h3 : ((2 * aN n i / p : ℕ) : ℝ) ≤ ((2 * aN n i : ℕ) : ℝ) / p := Nat.cast_div_le
      have h4 : ((2 * aN n i : ℕ) : ℝ) ≤ 1114 * n := by
        have := aN_le_a1 n i; push_cast; exact_mod_cast (by omega : 2 * aN n i ≤ 1114 * n)
      have h5 : ((2 * aN n i : ℕ) : ℝ) / p ≤ 1114 / (1000 * ε) := by
        rw [div_le_div_iff₀ hp0 (by positivity)]
        nlinarith
      have h6 : (poleCount p (aN n i) 0 : ℝ) ≤ ((2 * aN n i / p : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      linarith
    unfold Pc
    push_cast
    calc (∑ i, (poleCount p (aN n i) 0 : ℝ)) ≤ ∑ _i : Fin 34, (1114 / (1000 * ε) + 1) :=
          sum_le_sum (fun i _ => h1 i)
      _ = Ps := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hPs]; push_cast; ring
  -- the lower bound for λ_0
  have hlam : -(10005 / (1000 * ε)) - Ps ≤ (lamC p n 0 : ℝ) := by
    have hq : (((2 * bN n + 1) / p : ℕ) : ℝ) ≤ 2001 / (1000 * ε) := by
      have h3 : (((2 * bN n + 1) / p : ℕ) : ℝ) ≤ ((2 * bN n + 1 : ℕ) : ℝ) / p := Nat.cast_div_le
      have h4 : ((2 * bN n + 1 : ℕ) : ℝ) ≤ 2001 * n := by
        simp only [bN]; push_cast; linarith
      have h5 : ((2 * bN n + 1 : ℕ) : ℝ) / p ≤ 2001 / (1000 * ε) := by
        rw [div_le_div_iff₀ hp0 (by positivity)]
        nlinarith
      linarith
    have hnu : -(5 * (((2 * bN n + 1) / p : ℕ) : ℝ)) ≤ (nuP p n : ℝ) := by
      unfold nuP
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]
      have : (0 : ℝ) ≤ ∑ i, (((2 * aN n i / p : ℕ)) : ℝ) := by positivity
      linarith
    unfold lamC
    push_cast
    have : (0 : ℝ) ≤ (Zc p n 0 : ℝ) := by positivity
    have e : (10005 : ℝ) / (1000 * ε) = 5 * (2001 / (1000 * ε)) := by ring
    linarith
  -- the maximum
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' (nonempty_range_add_one (n := Pc p n 0))
    (fun m : ℕ => T * m - (lamC p n 0 - 4) * m)
  unfold H0
  rw [heq]
  have hmP : (m : ℝ) ≤ Pc p n 0 := by
    have := mem_range.mp hm; exact_mod_cast (by omega : m ≤ Pc p n 0)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  push_cast
  have hT : (T : ℝ) ≤ |(T : ℝ)| := le_abs_self _
  have hA : (T : ℝ) - (lamC p n 0 - 4) ≤ |(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps := by linarith
  have hB : 0 ≤ |(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps := by positivity
  have hmPs : (m : ℝ) ≤ Ps := hmP.trans hPc
  have key : ((T : ℝ) - (lamC p n 0 - 4)) * m ≤ Ps * (|(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps) := by
    rcases le_total ((T : ℝ) - (lamC p n 0 - 4)) 0 with h | h
    · have h1 := mul_nonneg (neg_nonneg.mpr h) hm0
      have h2 := mul_nonneg hPs0 hB
      have h3 : -((T : ℝ) - (lamC p n 0 - 4)) * m = -(((T : ℝ) - (lamC p n 0 - 4)) * m) := by ring
      rw [h3] at h1
      linarith
    · calc ((T : ℝ) - (lamC p n 0 - 4)) * m ≤ ((T : ℝ) - (lamC p n 0 - 4)) * Ps :=
            mul_le_mul_of_nonneg_left hmPs h
        _ ≤ (|(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps) * Ps := mul_le_mul_of_nonneg_right hA hPs0
        _ = Ps * (|(T : ℝ)| + 4 + 10005 / (1000 * ε) + Ps) := mul_comm _ _
  linarith [key]

end Beta38.Arith.LO
