module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalWeights.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalClassFacts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem PadicLower.sign (k : ℕ) : PadicLower p 0 ((-1 : ℚ) ^ k) := by
  rcases neg_one_pow_eq_or ℚ k with h | h <;> rw [h]
  · exact PadicLower.one
  · exact PadicLower.one.neg

theorem PadicLower.two_pow (k : ℕ) : PadicLower p 0 ((2 : ℚ) ^ k) := by
  have := PadicLower.natCast (p := p) (2 ^ k)
  push_cast at this
  exact this

theorem PadicLower.inv_pow_int {L : ℕ} {x : ℤ} (hx : x ≠ 0) (habs : |x| < (p : ℤ) ^ (L + 1)) (s : ℕ) :
    PadicLower p (-((s : ℤ) * L)) (((x : ℚ)) ^ s)⁻¹ := by
  apply PadicLower.inv
  rw [padicValRat.pow]
  have := valRat_le_of_abs_lt (p := p) hx habs
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem PadicLower.inv_pow_half (hp2 : p ≠ 2) {L : ℕ} {x : ℤ} (hx : x ≠ 0)
    (habs : |x| < (p : ℤ) ^ (L + 1)) (s : ℕ) :
    PadicLower p (-((s : ℤ) * L)) (((x : ℚ) / 2) ^ s)⁻¹ := by
  apply PadicLower.inv
  rw [padicValRat.pow, val_half_int hp2 x hx]
  have := valRat_le_of_abs_lt (p := p) hx habs
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem PadicLower.inv_pow_half_unit (hp2 : p ≠ 2) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) (s : ℕ) :
    PadicLower p 0 (((x : ℚ) / 2) ^ s)⁻¹ := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have h := PadicLower.inv (p := p) (q := ((x : ℚ) / 2) ^ s) (a := 0) (by
    rw [padicValRat.pow, val_half_int hp2 x hx0, valRat_eq_zero_of_not_dvd hx]; simp)
  simpa using h

theorem gam_lower (z : Fin 17 → ℚ) (l : ℕ) : PadicLower p (-(multiplicity p (denZ z) : ℤ)) (gam z l) := by
  unfold gam
  split_ifs with h
  · set k : Fin 17 := ⟨l / 2 - 1, by omega⟩
    right
    rw [padicValRat_def]
    have hd : (z k).den ∣ denZ z := Finset.dvd_prod_of_mem (fun k => (z k).den) (mem_univ k)
    have hD : denZ z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => (z k).den_nz)
    have h1 : multiplicity p (z k).den ≤ multiplicity p (denZ z) :=
      (multiplicity_dvd_iff_le hD).mp ((pow_multiplicity_dvd p (z k).den).trans hd)
    have : (0 : ℤ) ≤ padicValInt p (z k).num := Int.natCast_nonneg _
    omega
  · exact PadicLower.zero _

theorem halfPt_sub_int (m c : ℤ) : (m : ℚ) - halfPt c = ((2 * m - (2 * c + 1) : ℤ) : ℚ) / 2 := by
  simp only [halfPt]; push_cast; ring

theorem W0_lower (n L : ℕ) (z : Fin 17 → ℚ) (c : ℤ) (hc : c ∈ win n) (l : ℕ)
    (hL : 4 * bN n < p ^ (L + 1)) :
    PadicLower p (-(((l + 4 : ℕ) : ℤ) * L) - multiplicity p (denZ z)) (W0 n z c l) := by
  unfold W0
  have hg := (gam_lower (p := p) z l).mono (show -(((l + 4 : ℕ) : ℤ) * L) - multiplicity p (denZ z) ≤
    -(multiplicity p (denZ z) : ℤ) by
      have : (0 : ℤ) ≤ ((l + 4 : ℕ) : ℤ) * L := by positivity
      omega)
  have hb : PadicLower p (-(((l + 4 : ℕ) : ℤ) * L) - multiplicity p (denZ z))
      (partialBeta ((bN n : ℤ) - c).toNat (l + 4) : ℚ) := by
    unfold partialBeta
    apply padicLower_sum
    intro t ht
    simp only [mem_range] at ht
    simp only [mem_Ico] at hc
    have hx : (2 * (t : ℤ) + 1) ≠ 0 := by omega
    have habs : |2 * (t : ℤ) + 1| < (p : ℤ) ^ (L + 1) := by
      rw [abs_of_pos (by omega)]
      have : ((4 * bN n : ℕ) : ℤ) < ((p ^ (L + 1) : ℕ) : ℤ) := by exact_mod_cast hL
      push_cast at this
      omega
    have h := (PadicLower.sign (p := p) t).mul (PadicLower.inv_pow_int hx habs (l + 4))
    have e : (-1 : ℚ) ^ t / (2 * (t : ℚ) + 1) ^ (l + 4) =
        (-1 : ℚ) ^ t * ((((2 * (t : ℤ) + 1 : ℤ)) : ℚ) ^ (l + 4))⁻¹ := by push_cast; ring
    rw [e]
    refine h.mono ?_
    have : (0 : ℤ) ≤ multiplicity p (denZ z) := by positivity
    linarith
  have h := ((PadicLower.sign (p := p) (c.natAbs + 1)).mul (PadicLower.two_pow (l + 4))).mul (hg.sub hb)
  simpa using h

theorem swapTerm_lower (hp2 : p ≠ 2) (n L : ℕ) (c m : ℤ) (hc : c ∈ win n) (hm : m ∈ Icc (-(bN n : ℤ)) (bN n))
    (s : ℕ) (hL : 4 * bN n < p ^ (L + 1)) :
    PadicLower p (-((s : ℤ) * L)) ((-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ s) := by
  simp only [mem_Ico] at hc
  simp only [mem_Icc] at hm
  rw [halfPt_sub_int, div_eq_mul_inv]
  have hx : (2 * m - (2 * c + 1)) ≠ 0 := by omega
  have habs : |2 * m - (2 * c + 1)| < (p : ℤ) ^ (L + 1) := by
    have : ((4 * bN n : ℕ) : ℤ) < ((p ^ (L + 1) : ℕ) : ℤ) := by exact_mod_cast hL
    push_cast at this
    rw [abs_lt]; constructor <;> omega
  simpa using (PadicLower.sign (p := p) m.natAbs).mul (PadicLower.inv_pow_half hp2 hx habs s)

theorem swapTerm_unit (hp2 : p ≠ 2) (c m : ℤ) (s : ℕ) (h : ¬ (p : ℤ) ∣ 2 * m - (2 * c + 1)) :
    PadicLower p 0 ((-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ s) := by
  rw [halfPt_sub_int, div_eq_mul_inv]
  simpa using (PadicLower.sign (p := p) m.natAbs).mul (PadicLower.inv_pow_half_unit hp2 h s)

theorem natCast_val_eq_zero {N : ℕ} (h : ¬ p ∣ N) : multiplicity p N = 0 :=
  multiplicity_eq_zero_of_not_dvd h

theorem W_lower (hp2 : p ≠ 2) (n : ℕ) (z : Fin 17 → ℚ) (c : ℤ) (hc : c ∈ win n) (l : ℕ)
    (hL : 4 * bN n < p ^ 2) (hD : ¬ p ∣ denZ z) : PadicLower p (-((l : ℤ) + 4)) (W p n z c l) := by
  unfold W
  have h0 := W0_lower (p := p) n 1 z c hc l hL
  rw [natCast_val_eq_zero hD] at h0
  have h1 : PadicLower p (-((l : ℤ) + 4)) (∑ m ∈ swapSet p n, (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ (l + 4)) := by
    apply padicLower_sum
    intro m hm
    have := swapTerm_lower hp2 n 1 c m hc (mem_swapSet.mp hm).1 (l + 4) hL
    refine this.mono ?_
    push_cast; omega
  refine (PadicLower.add (h0.mono ?_) h1)
  push_cast; omega

theorem negOnePow_natAbs (x : ℤ) : (-1 : ℚ) ^ x.natAbs = (-1 : ℚ) ^ x := by
  rcases Int.natAbs_eq x with h | h
  · conv_rhs => rw [h]
    rw [zpow_natCast]
  · conv_rhs => rw [h]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]

theorem partialBeta_eq (c : ℤ) (b : ℕ) (hc : c ≤ b) (s : ℕ) :
    (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ s * partialBeta ((b : ℤ) - c).toNat s =
      ∑ m ∈ Ioc c (b : ℤ), (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ s := by
  unfold partialBeta
  rw [mul_sum]
  apply Finset.sum_nbij' (fun t : ℕ => c + 1 + (t : ℤ)) (fun m => (m - c - 1).toNat)
  · intro t ht; simp only [mem_range] at ht; simp only [mem_Ioc]; omega
  · intro m hm; simp only [mem_Ioc] at hm; simp only [mem_range]; omega
  · intro t _; show (c + 1 + (t : ℤ) - c - 1).toNat = t; omega
  · intro m hm; simp only [mem_Ioc] at hm; show c + 1 + ((m - c - 1).toNat : ℤ) = m; omega
  · intro t _
    have hsign : (-1 : ℚ) ^ (c + 1 + (t : ℤ)).natAbs = (-1 : ℚ) ^ (c.natAbs + 1) * (-1) ^ t := by
      rw [negOnePow_natAbs, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← negOnePow_natAbs c,
        zpow_one, zpow_natCast, pow_succ]
    have hden : ((c + 1 + (t : ℤ) : ℤ) : ℚ) - halfPt c = (2 * (t : ℚ) + 1) / 2 := by
      simp only [halfPt]; push_cast; ring
    rw [hsign, hden, div_pow]
    have : (2 * (t : ℚ) + 1) ≠ 0 := by positivity
    field_simp

theorem W_good (hp2 : p ≠ 2) (n : ℕ) (z : Fin 17 → ℚ) (c : ℤ) (hc0 : c ∈ blk n 0) (hgood : good p n c)
    (l : ℕ) (hD : ¬ p ∣ denZ z) : PadicLower p 0 (W p n z c l) := by
  have hcb : c ≤ (bN n : ℤ) := by
    have := aN_le_bN n 0; simp only [mem_Ico] at hc0; omega
  set f : ℤ → ℚ := fun m => (-1 : ℚ) ^ m.natAbs / ((m : ℚ) - halfPt c) ^ (l + 4) with hf
  set S := swapSet p n
  set I := Ioc c (bN n : ℤ)
  have hW : W p n z c l = (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * gam z l -
      ∑ m ∈ I \ S, f m + ∑ m ∈ S \ I, f m := by
    unfold W W0
    have e1 := partialBeta_eq c (bN n) hcb (l + 4)
    have e2 := Finset.sum_inter_add_sum_sdiff I S f
    have e3 := Finset.sum_inter_add_sum_sdiff S I f
    rw [inter_comm] at e3
    have : (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * (gam z l - partialBeta ((bN n : ℤ) - c).toNat (l + 4)) =
        (-1 : ℚ) ^ (c.natAbs + 1) * 2 ^ (l + 4) * gam z l - ∑ m ∈ I, f m := by
      rw [← e1]; ring
    rw [this]
    change _ + ∑ m ∈ S, f m = _
    linear_combination e2 - e3
  rw [hW]
  have hg : PadicLower p 0 (gam z l) := by
    have := gam_lower (p := p) z l
    rwa [natCast_val_eq_zero hD, Nat.cast_zero, neg_zero] at this
  have hA := ((PadicLower.sign (p := p) (c.natAbs + 1)).mul (PadicLower.two_pow (l + 4))).mul hg
  simp only [add_zero] at hA
  refine (hA.sub ?_).add ?_
  · apply padicLower_sum
    intro m hm
    rw [mem_sdiff] at hm
    apply swapTerm_unit hp2
    intro hdvd
    apply hm.2
    simp only [I, mem_Ioc] at hm
    refine mem_swapSet.mpr ⟨?_, c, hc0, hm.1.1, hdvd, hgood⟩
    simp only [mem_Icc, mem_Ico] at hc0 ⊢
    have := aN_le_bN n 0
    omega
  · apply padicLower_sum
    intro m hm
    rw [mem_sdiff] at hm
    obtain ⟨hmI, c', hc', hc'm, hd', _⟩ := mem_swapSet.mp hm.1
    apply swapTerm_unit hp2
    intro hdvd
    have h2 : (p : ℤ) ∣ 2 * (c' - c) := by
      have := dvd_sub hdvd hd'
      convert this using 1; ring
    have hcc := node_unique hp2 n c c' hc0 hc' hgood.2 ((dvd_two_mul_iff hp2 _).mp h2)
    subst hcc
    apply hm.2
    simp only [I, mem_Ioc]
    simp only [mem_Icc] at hmI
    exact ⟨hc'm, hmI.2⟩

end Beta38.Arith.LO
