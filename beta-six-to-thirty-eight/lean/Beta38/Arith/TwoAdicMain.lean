module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/TwoAdicMain.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.TwoAdicEntry

@[expose] public section

noncomputable section

namespace Beta38.Arith.TwoAdic

open Polynomial BetaIrr.Arith Finset Filter Topology

def Zb (z : Fin 17 → ℚ) : ℤ := ∑ k, ((padicValRat 2 (z k)).natAbs : ℤ)

theorem Zb_nonneg (z : Fin 17 → ℚ) : 0 ≤ Zb z := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem vge_z (z : Fin 17 → ℚ) (k : Fin 17) : vge 2 (-Zb z) (z k) := by
  intro _
  have h1 : -(((padicValRat 2 (z k)).natAbs : ℤ)) ≤ padicValRat 2 (z k) := by
    rw [Int.natCast_natAbs]; exact neg_abs_le _
  have h2 : ((padicValRat 2 (z k)).natAbs : ℤ) ≤ Zb z :=
    single_le_sum (f := fun k => ((padicValRat 2 (z k)).natAbs : ℤ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_univ k)
  linarith

theorem vge_odd_pow (l s : ℕ) : vge 2 0 (((2 * (l : ℚ) + 1) ^ s)⁻¹) := by
  refine vge_mono (vge_inv (p := 2) (b := 0) ?_) (by norm_num)
  have h : (2 * (l : ℚ) + 1) = ((2 * l + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [h, padicValRat.pow, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * l + 1)]
  simp

theorem partialBeta_vge (k s : ℕ) : vge 2 0 (partialBeta (K := ℚ) k s) := by
  unfold partialBeta
  refine vge_sum _ _ fun l _ => ?_
  rw [div_eq_mul_inv]
  simpa using vge_mul (vge_neg_one_pow (p := 2) l) (vge_odd_pow l s)

theorem vge_two_pow (m : ℕ) : vge 2 0 ((2 : ℚ) ^ m) := by
  have := vge_pow (vge_nat (p := 2) 2) m
  simpa using this

theorem rPart_apply (n : ℕ) (P : ℚ[X]) :
    rPart (K := ℚ) n P = -∑ c ∈ Ico (-(bN n : ℤ)) (bN n), ∑ l ∈ Icc 1 34,
      ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℚ) *
        partialBeta ((bN n : ℤ) - c).toNat (l + 4)) *
      coeffAt (halfPt c) (-(l : ℤ)) (testRat n P) := by
  simp only [rPart, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]

theorem cPart_apply (n j : ℕ) (P : ℚ[X]) :
    cPart (K := ℚ) n j P = ∑ c ∈ Ico (-(bN n : ℤ)) (bN n),
      ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (2 * j) * ((2 * j - 1).choose 4 : ℚ)) *
      coeffAt (halfPt c) (-((2 * j - 4 : ℕ) : ℤ)) (testRat n P) := by
  simp only [cPart, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]

theorem entry_vge (n : ℕ) (hn : 1 ≤ n) (z : Fin 17 → ℚ) (i j : Fin (Nn n)) :
    vge 2 (-(Abd n + Zb z)) (ratMat n z i j) := by
  have hZ := Zb_nonneg z
  unfold ratMat
  refine vge_add ?_ ?_
  · rw [rPart_apply]
    refine vge_mono (b := -Abd n) (vge_neg (vge_sum _ _ fun c hc => vge_sum _ _ fun l _ => ?_))
      (by linarith)
    have hw : vge 2 0 ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * ((l + 3).choose 4 : ℚ) *
        partialBeta ((bN n : ℤ) - c).toNat (l + 4)) := by
      have := vge_mul (vge_mul (vge_mul (vge_neg_one_pow (p := 2) (c.natAbs + 1)) (vge_two_pow (l + 4)))
        (vge_nat (p := 2) ((l + 3).choose 4)))
        (partialBeta_vge ((bN n : ℤ) - c).toNat (l + 4))
      simpa using this
    simpa using vge_mul hw (laurent_vge n hn c hc l i j i.isLt j.isLt)
  · refine vge_sum _ _ fun k _ => ?_
    rw [cPart_apply]
    have hs : vge 2 (-Abd n) (cPart (K := ℚ) n (k.val + 3) (basisE i.val * basisE j.val)) := by
      rw [cPart_apply]
      refine vge_sum _ _ fun c hc => ?_
      have hw : vge 2 0 ((-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (2 * (k.val + 3)) *
          ((2 * (k.val + 3) - 1).choose 4 : ℚ)) := by
        have := vge_mul (vge_mul (vge_neg_one_pow (p := 2) (c.natAbs + 1)) (vge_two_pow (2 * (k.val + 3))))
          (vge_nat (p := 2) ((2 * (k.val + 3) - 1).choose 4))
        simpa using this
      simpa using vge_mul hw (laurent_vge n hn c hc (2 * (k.val + 3) - 4) i j i.isLt j.isLt)
    rw [cPart_apply] at hs
    refine vge_mono (vge_mul (vge_z z k) hs) ?_
    linarith

theorem det_vge {k : ℕ} (A : ℤ) (Mx : Matrix (Fin k) (Fin k) ℚ) (h : ∀ i j, vge 2 (-A) (Mx i j)) :
    vge 2 (-(k * A)) Mx.det := by
  rw [Matrix.det_apply']
  refine vge_sum _ _ fun σ _ => ?_
  have hp := vge_prod (p := 2) univ (fun i => Mx (σ i) i) (fun _ => -A) fun i _ => h (σ i) i
  have := vge_mul (vge_int (p := 2) (Equiv.Perm.sign σ : ℤ)) hp
  refine vge_mono this (le_of_eq ?_)
  simp [sum_const, card_univ, Fintype.card_fin]

theorem tendsto_log_div_nat : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp

theorem Lg_le_log (n : ℕ) (hn : 1 ≤ n) :
    (Lg n : ℝ) ≤ (Real.log 6000 + Real.log n) / Real.log 2 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2, ← Real.log_mul (by norm_num) (by positivity)]
  have hp := Nat.pow_log_le_self 2 (x := 6000 * n) (by omega)
  have hp' : ((2 : ℝ) ^ Lg n) ≤ 6000 * n := by exact_mod_cast hp
  have := Real.log_le_log (by positivity) hp'
  rwa [Real.log_pow] at this

theorem tendsto_Lg_div : Tendsto (fun n : ℕ => (Lg n : ℝ) / n) atTop (𝓝 0) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hup : Tendsto (fun n : ℕ => (Real.log 6000 / Real.log 2) * (1 / (n : ℝ)) +
      (1 / Real.log 2) * (Real.log n / n)) atTop (𝓝 0) := by
    have := ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (Real.log 6000 / Real.log 2)).add
      (tendsto_log_div_nat.const_mul (1 / Real.log 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Lg_le_log n hn
    rw [div_le_iff₀ hn']
    have e : ((Real.log 6000 / Real.log 2) * (1 / (n : ℝ)) + (1 / Real.log 2) * (Real.log n / n)) * n =
        (Real.log 6000 + Real.log n) / Real.log 2 := by
      field_simp
    rw [e]; exact this

theorem twoAdic : TwoAdicProp := by
  intro z
  refine ⟨fun n => 4700 * n * (150 + 150 * (Lg n : ℝ) + (Zb z : ℝ)), ?_, ?_⟩
  · have hlim := ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (4700 * (150 + (Zb z : ℝ)))).add
      (tendsto_Lg_div.const_mul (4700 * 150))
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · intro n hn rows cols hdet
    have hent : ∀ i j, vge 2 (-(Abd n + Zb z)) (((ratMat n z).submatrix rows cols) i j) :=
      fun i j => entry_vge n hn z (rows i) (cols j)
    have hv := det_vge _ _ hent hdet
    have hK : (Kn n : ℝ) ≤ 4700 * n := by
      have : Kn n ≤ 4700 * n := by unfold Kn; omega
      exact_mod_cast this
    have hA : (0 : ℝ) ≤ (Abd n : ℝ) + Zb z := by
      have := Zb_nonneg z
      have : (0 : ℤ) ≤ Abd n := by unfold Abd; positivity
      exact_mod_cast (by linarith : (0 : ℤ) ≤ Abd n + Zb z)
    have hv' : -((Kn n : ℝ) * ((Abd n : ℝ) + Zb z)) ≤
        (padicValRat 2 ((ratMat n z).submatrix rows cols).det : ℝ) := by
      exact_mod_cast hv
    have hmul := mul_le_mul_of_nonneg_right hK hA
    have hAbd : (Abd n : ℝ) = 20000 * n + 150 + 150 * (Lg n : ℝ) := by
      unfold Abd; push_cast; ring
    rw [hAbd] at hmul
    rw [hAbd] at hv'
    refine le_trans (le_trans (le_of_eq ?_) (neg_le_neg hmul)) hv'
    unfold Analytic.Cc
    ring

end Beta38.Arith.TwoAdic

namespace Beta38.Arith

theorem twoAdic : TwoAdicProp := TwoAdic.twoAdic

end Beta38.Arith
