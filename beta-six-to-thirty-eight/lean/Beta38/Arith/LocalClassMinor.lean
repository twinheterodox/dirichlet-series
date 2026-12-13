module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalClassMinor.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalGram

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem PhiL_apply (n : ℕ) (z : Fin 17 → ℚ) (ρ : ℕ) (P : ℚ[X]) :
    PhiL p n z ρ P = ∑ c ∈ classSet p n ρ, ∑ l ∈ Icc 1 34,
      ((l + 3).choose 4 : ℚ) * W p n z c l * kap n P c l := by
  simp only [PhiL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]

theorem sum_lc_one_Z (n : ℕ) (c : ℤ) :
    ∑ j ∈ Icc (-(bN n : ℤ)) (bN n), (lc p 1 (2 * c + 1 + 2 * j) : ℤ) = Zcnt p n c := by
  simp only [lc_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_boole]
  rfl

theorem sum_lc_one_P (n : ℕ) (c : ℤ) :
    ∑ i, ∑ c' ∈ blk n i, (lc p 1 (c' - c) : ℤ) = Pcnt p n c := by
  simp only [lc_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
  unfold Pcnt
  push_cast
  rfl

theorem abs_sub_lt (n : ℕ) (hp : 10000 * n < p ^ 2) (c c' : ℤ) (hc : c ∈ win n) (i : Fin 34)
    (hc' : c' ∈ blk n i) : |c' - c| < (p : ℤ) ^ (1 + 1) := by
  have h1 := aN_le_a1 n i
  have hp' : ((10000 * n : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at hp'
  simp only [mem_Ico, bN] at hc hc'
  push_cast at hc
  rw [show (1 : ℕ) + 1 = 2 from rfl, abs_lt]; constructor <;> omega

theorem hb_of {n : ℕ} (hp : 10000 * n < p ^ 2) : 2 * bN n + 1 < p ^ 2 := by
  have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt
  simp only [bN]; omega

theorem h4_of {n : ℕ} (hp : 10000 * n < p ^ 2) : 4 * bN n < p ^ 2 := by
  simp only [bN]; omega

theorem kap_uchart (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (c : ℤ) (hc : c ∈ win n) (P : ℚ[X])
    (w : ℤ) (hP : SLower p (halfPt c) 1 w (algebraMap ℚ[X] (RatFunc ℚ) (P.comp (X ^ 2)))) (l : ℕ) :
    PadicLower p (lamC p n (key p c) + w + l) (kap n P c l) := by
  have h := testRat_slower (p := p) n c 1 w (fun j => (lc p 1 (2 * c + 1 + 2 * j) : ℤ))
    (fun c' => (lc p 1 (c' - c) : ℤ)) P
    (fun j hj => by
      have hne : 2 * c + 1 + 2 * j ≠ 0 := by omega
      refine ⟨by exact_mod_cast lc_le p 1 _, ?_⟩
      rw [halfPt_add_int, val_half_int hp2 _ hne]
      exact lc_le_val hne)
    (by simp [lc_zero])
    (fun i c' hc' hne => by
      have hx : c' - c ≠ 0 := sub_ne_zero.mpr hne
      have habs := abs_sub_lt n hp c c' hc i hc'
      have e : ((c : ℚ) - c') = -(((c' - c : ℤ)) : ℚ) := by push_cast; ring
      rw [e, padicValRat.neg]
      refine ⟨by have := valRat_le_of_abs_lt (p := p) hx habs; simpa using this, ?_⟩
      exact (lc_eq_val hx habs).symm.le)
    hP
  have hb : 2 * bN n + 1 < p ^ 2 := hb_of hp
  rw [sum_lc_one_Z, sum_lc_one_P, Zcnt_eq hp2, Pcnt_eq hp2, val_normConst_large n hb] at h
  have hk := h (-(l : ℤ))
  refine hk.mono (le_of_eq ?_)
  unfold lamC; ring

theorem kap_flat (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (c : ℤ) (hc0 : c ∈ blk n 0)
    (hnode : nodes p n (key p c) ≤ 1) (i j l : ℕ) : PadicLower p (nuP p n) (kap n (Bp i * Bp j) c l) := by
  have h := testRat_slower (p := p) n c 0 0 (fun _ => 0) (fun _ => 0) (Bp i * Bp j)
    (fun j hj => by
      have hne : 2 * c + 1 + 2 * j ≠ 0 := by omega
      refine ⟨le_rfl, ?_⟩
      rw [halfPt_add_int, val_half_int hp2 _ hne]
      exact valRat_int_nonneg _)
    le_rfl
    (fun i' c' hc' hne => by
      have hnd : ¬ (p : ℤ) ∣ c - c' := by
        intro hd
        exact hne (node_unique hp2 n c c' hc0 (blk_sub_blk0 n i' hc') hnode (by
          rw [dvd_sub_comm]; exact hd))
      have e : ((c : ℚ) - c') = (((c - c' : ℤ)) : ℚ) := by push_cast; ring
      rw [e, valRat_eq_zero_of_not_dvd hnd]
      exact ⟨le_rfl, le_rfl⟩)
    (slower_BpBp c 0 le_rfl i j)
  have hb : 2 * bN n + 1 < p ^ 2 := hb_of hp
  rw [val_normConst_large n hb] at h
  have hk := h (-(l : ℤ))
  refine hk.mono (le_of_eq ?_)
  simp

abbrev Qm (ρ : ℕ) : ℚ[X] := X - C ((((ρ : ℤ)) : ℚ) ^ 2)

theorem kap_Q (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (ρ : ℕ) (c : ℤ) (hc : c ∈ classSet p n ρ)
    (K l : ℕ) : PadicLower p (lamC p n ρ + K + l) (kap n (Qm ρ ^ K) c l) := by
  obtain ⟨hcw, hkey⟩ := mem_classSet.mp hc
  have hQ := SLower.Q_chart (p := p) hp2 c (ρ : ℤ) K (by rw [← hkey]; exact key_cases hp2 c)
  have h := kap_uchart hp2 n hp c hcw (Qm ρ ^ K) K hQ l
  rwa [hkey] at h

theorem natChoose_lower (l : ℕ) : PadicLower p 0 (((l + 3).choose 4 : ℕ) : ℚ) := PadicLower.natCast _

theorem PhiL_Q_any (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (z : Fin 17 → ℚ) (hD : ¬ p ∣ denZ z)
    (ρ K : ℕ) : PadicLower p (lamC p n ρ - 4 + K) (PhiL p n z ρ (Qm ρ ^ K)) := by
  rw [PhiL_apply]
  apply padicLower_sum; intro c hc
  apply padicLower_sum; intro l hl
  have hl20 := (mem_Icc.mp hl).2
  have h4 : 4 * bN n < p ^ 2 := h4_of hp
  have hW := W_lower hp2 n z c (mem_classSet.mp hc).1 l h4 hD
  have h := ((natChoose_lower (p := p) l).mul hW).mul (kap_Q hp2 n hp ρ c hc K l)
  refine h.mono (le_of_eq ?_)
  ring

theorem PhiL_Q_good (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (z : Fin 17 → ℚ) (hD : ¬ p ∣ denZ z)
    (ρ : ℕ) (hρ : ρ ≠ 0) (hnode : nodes p n ρ ≤ 1) (K : ℕ) :
    PadicLower p (lamC p n ρ + 1 + K) (PhiL p n z ρ (Qm ρ ^ K)) := by
  rw [PhiL_apply]
  apply padicLower_sum; intro c hc
  apply padicLower_sum; intro l hl
  have hl1 := (mem_Icc.mp hl).1
  by_cases hc0 : c ∈ blk n 0
  · have hkey := (mem_classSet.mp hc).2
    have hW := W_good hp2 n z c hc0 ⟨by rw [hkey]; exact hρ, by rw [hkey]; exact hnode⟩ l hD
    have h := ((natChoose_lower (p := p) l).mul hW).mul (kap_Q hp2 n hp ρ c hc K l)
    refine h.mono ?_
    push_cast; omega
  · rw [kap_eq_zero_of_not_pole n _ c hc0 l hl1, mul_zero]
    exact PadicLower.zero _

theorem PhiL_flat (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (z : Fin 17 → ℚ) (hD : ¬ p ∣ denZ z)
    (ρ : ℕ) (hρ : ρ ≠ 0) (hnode : nodes p n ρ ≤ 1) (i j : ℕ) :
    PadicLower p (nuP p n) (PhiL p n z ρ (Bp i * Bp j)) := by
  rw [PhiL_apply]
  apply padicLower_sum; intro c hc
  apply padicLower_sum; intro l hl
  have hl1 := (mem_Icc.mp hl).1
  by_cases hc0 : c ∈ blk n 0
  · have hkey := (mem_classSet.mp hc).2
    have hW := W_good hp2 n z c hc0 ⟨by rw [hkey]; exact hρ, by rw [hkey]; exact hnode⟩ l hD
    have h := ((natChoose_lower (p := p) l).mul hW).mul
      (kap_flat hp2 n hp c hc0 (by rw [hkey]; exact hnode) i j l)
    simpa using h
  · rw [kap_eq_zero_of_not_pole n _ c hc0 l hl1, mul_zero]
    exact PadicLower.zero _

theorem PhiL_BB_any (hp2 : p ≠ 2) (n : ℕ) (hp : 10000 * n < p ^ 2) (z : Fin 17 → ℚ) (hD : ¬ p ∣ denZ z)
    (ρ : ℕ) (i j : ℕ) : PadicLower p (lamC p n ρ - 4) (PhiL p n z ρ (Bp i * Bp j)) := by
  rw [PhiL_apply]
  apply padicLower_sum; intro c hc
  apply padicLower_sum; intro l hl
  obtain ⟨hcw, hkey⟩ := mem_classSet.mp hc
  have h4 : 4 * bN n < p ^ 2 := h4_of hp
  have hW := W_lower hp2 n z c hcw l h4 hD
  have hk := kap_uchart hp2 n hp c hcw (Bp i * Bp j) 0 (slower_BpBp c 1 (by norm_num) i j) l
  rw [hkey] at hk
  have h := ((natChoose_lower (p := p) l).mul hW).mul hk
  refine h.mono (le_of_eq ?_)
  ring

theorem gram_det_zero_of_Pc (hp2 : p ≠ 2) (n : ℕ) (z : Fin 17 → ℚ) (ρ m : ℕ) (F G : Fin m → ℕ)
    (hm : Pc p n ρ < m) :
    (polynomialGram (PhiL p n z ρ) (fun i => Bp (F i)) (fun j => Bp (G j))).det = 0 :=
  polynomialGram_det_zero_of_capacity _ _ _ (Ann p n ρ) (Ann_monic n ρ) (PhiL_Ann hp2 n z ρ)
    (by rw [Ann_natDegree]; exact hm)

theorem classMinor : ClassMinorProp := by
  intro n p z hn hp hp2 hsq hD ρ hρ T m F G hF hG
  have := Fact.mk hp
  have hρ0 : ρ ≠ 0 := by simp only [mem_Icc] at hρ; omega
  by_cases hm : Pc p n ρ < m
  · rw [gram_det_zero_of_Pc hp2 n z ρ m F G hm]
    exact PadicLower.zero _
  push Not at hm
  have hH : T * m - gCost p n ρ m ≤ Hdual p n ρ T :=
    Finset.le_sup' (fun m => T * m - gCost p n ρ m) (mem_range.mpr (by omega))
  have hint := fun i k => Bp_taylor_int (p := p) hp2 (ρ : ℤ) i k
  suffices h : PadicLower p (gCost p n ρ m)
      (polynomialGram (PhiL p n z ρ) (fun i => Bp (F i)) (fun j => Bp (G j))).det from
    h.mono (by omega)
  unfold gCost
  split_ifs with hnode
  · have h1 := gram_minor_lower (p := p) (PhiL p n z ρ) _ (Nn n) m F G hF hG (lamC p n ρ + 1) hint
      (fun K => PhiL_Q_good hp2 n hsq z hD ρ hρ0 hnode K)
    have h2 := padicLower_det_uniform (p := p)
      (polynomialGram (PhiL p n z ρ) (fun i => Bp (F i)) (fun j => Bp (G j))) (nuP p n)
      (fun i j => PhiL_flat hp2 n hsq z hD ρ hρ0 hnode _ _)
    simp only [Fintype.card_fin] at h2
    refine (h1.max h2).mono (le_of_eq ?_)
    congr 1 <;> ring
  · have h1 := gram_minor_lower (p := p) (PhiL p n z ρ) _ (Nn n) m F G hF hG (lamC p n ρ - 4) hint
      (fun K => PhiL_Q_any hp2 n hsq z hD ρ K)
    refine h1.mono (le_of_eq ?_)
    ring

theorem class0Minor : Class0MinorProp := by
  intro n p z hn hp hp2 hsq hD T m F G hF hG
  have := Fact.mk hp
  by_cases hm : Pc p n 0 < m
  · rw [gram_det_zero_of_Pc hp2 n z 0 m F G hm]
    exact PadicLower.zero _
  push Not at hm
  have hH : T * m - (lamC p n 0 - 4) * m ≤ H0 p n T :=
    Finset.le_sup' (fun m : ℕ => T * m - (lamC p n 0 - 4) * m) (mem_range.mpr (by omega))
  have h2 := padicLower_det_uniform (p := p)
    (polynomialGram (PhiL p n z 0) (fun i => Bp (F i)) (fun j => Bp (G j))) (lamC p n 0 - 4)
    (fun i j => PhiL_BB_any hp2 n hsq z hD 0 _ _)
  simp only [Fintype.card_fin] at h2
  refine h2.mono ?_
  linarith

end Beta38.Arith.LO
