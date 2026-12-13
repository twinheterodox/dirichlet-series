module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalSmall.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalH0
public import Beta38.Arith.LocalRatMat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem slower_Bp_layer (c : ℤ) (L i : ℕ) :
    SLower p (halfPt c) L (∑ x ∈ Ico (-(i : ℤ)) i, (lc p L (c - x) : ℤ))
      (algebraMap ℚ[X] (RatFunc ℚ) ((Bp i).comp (X ^ 2))) := by
  rw [Bp_comp]
  apply SLower.ptProd_halfPt
  intro x _
  refine ⟨by exact_mod_cast lc_le p L _, ?_⟩
  by_cases h : x = c
  · left; exact h
  · right
    have hx : c - x ≠ 0 := by omega
    have := lc_le_val (p := p) (L := L) hx
    push_cast at this
    exact this

theorem sum_lc_Bp_lower (c : ℤ) (L i : ℕ) (hi : 2 * i < p ^ (L + 1)) :
    (multiplicity p (2 * i).factorial : ℤ) ≤ ∑ x ∈ Ico (-(i : ℤ)) i, (lc p L (c - x) : ℤ) := by
  rw [legendre _ _ hi, sum_lc]
  apply sum_le_sum
  intro k _
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have h := (count_dvd_bounds (-(i : ℤ)) c (2 * i) (p ^ k) hpk).1
  have hset : (Ico (-(i : ℤ)) i).filter (fun x => (p : ℤ) ^ k ∣ c - x) =
      (Ico (-(i : ℤ)) (-(i : ℤ) + ((2 * i : ℕ) : ℤ))).filter (fun x => ((p ^ k : ℕ) : ℤ) ∣ x - c) := by
    ext x
    simp only [mem_filter, mem_Ico]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rwa [dvd_sub_comm]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rwa [dvd_sub_comm]⟩
  rw [hset]
  exact_mod_cast h

theorem sum_lc_Z_lower (hp2 : p ≠ 2) (c : ℤ) (L n : ℕ) (hb : 2 * bN n + 1 < p ^ (L + 1)) :
    (multiplicity p (2 * bN n + 1).factorial : ℤ) ≤
      ∑ j ∈ Icc (-(bN n : ℤ)) (bN n), (lc p L (2 * c + 1 + 2 * j) : ℤ) := by
  rw [legendre _ _ hb, sum_lc]
  apply sum_le_sum
  intro k _
  have hodd : Odd (p ^ k) := Odd.pow ((Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2)
  have h := count_odd_lo c (bN n) (p ^ k) hodd
  push_cast at h
  exact_mod_cast h

theorem sum_lc_P_upper (c : ℤ) (L n : ℕ) (ha : ∀ i, 2 * aN n i < p ^ (L + 1)) :
    ∑ i, ∑ c' ∈ blk n i, (lc p L (c' - c) : ℤ) ≤ ∑ i, ((multiplicity p (2 * aN n i).factorial : ℤ) + L) := by
  apply sum_le_sum
  intro i _
  rw [legendre _ _ (ha i), sum_lc]
  have hk : ∀ k ∈ Icc 1 L, (((blk n i).filter (fun x => (p : ℤ) ^ k ∣ x - c)).card : ℤ) ≤
      ((2 * aN n i / p ^ k : ℕ) : ℤ) + 1 := by
    intro k _
    have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    have h := (count_dvd_bounds (-(aN n i : ℤ)) c (2 * aN n i) (p ^ k) hpk).2
    have hset : (blk n i).filter (fun x => (p : ℤ) ^ k ∣ x - c) =
        (Ico (-(aN n i : ℤ)) (-(aN n i : ℤ) + ((2 * aN n i : ℕ) : ℤ))).filter
          (fun x => ((p ^ k : ℕ) : ℤ) ∣ x - c) := by
      ext x
      simp only [mem_filter, mem_Ico]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    exact_mod_cast h
  calc ∑ k ∈ Icc 1 L, (((blk n i).filter (fun x => (p : ℤ) ^ k ∣ x - c)).card : ℤ)
      ≤ ∑ k ∈ Icc 1 L, (((2 * aN n i / p ^ k : ℕ) : ℤ) + 1) := sum_le_sum hk
    _ = ∑ k ∈ Icc 1 L, ((2 * aN n i / p ^ k : ℕ) : ℤ) + L := by
      rw [sum_add_distrib]; simp

theorem abs_sub_lt_L (n L : ℕ) (hp : 10000 * n < p ^ (L + 1)) (c c' : ℤ) (hc : c ∈ win n) (i : Fin 34)
    (hc' : c' ∈ blk n i) : |c' - c| < (p : ℤ) ^ (L + 1) := by
  have h1 := aN_le_a1 n i
  have hp' : ((10000 * n : ℕ) : ℤ) < ((p ^ (L + 1) : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at hp'
  simp only [mem_Ico, bN] at hc hc'
  push_cast at hc
  rw [abs_lt]; constructor <;> omega

theorem kap_small (hp2 : p ≠ 2) (n L : ℕ) (hL : 10000 * n < p ^ (L + 1)) (c : ℤ) (hc : c ∈ win n)
    (i j : ℕ) (hi : i < Nn n) (hj : j < Nn n) (l : ℕ) :
    PadicLower p ((multiplicity p (2 * i).factorial : ℤ) + multiplicity p (2 * j).factorial - 34 * L + L * l)
      (kap n (Bp i * Bp j) c l) := by
  have hP : SLower p (halfPt c) L (∑ x ∈ Ico (-(i : ℤ)) i, (lc p L (c - x) : ℤ) +
      ∑ x ∈ Ico (-(j : ℤ)) j, (lc p L (c - x) : ℤ))
      (algebraMap ℚ[X] (RatFunc ℚ) ((Bp i * Bp j).comp (X ^ 2))) := by
    rw [mul_comp, map_mul]
    exact (slower_Bp_layer c L i).mul (slower_Bp_layer c L j)
  have h := testRat_slower (p := p) n c L _ (fun j => (lc p L (2 * c + 1 + 2 * j) : ℤ))
    (fun c' => (lc p L (c' - c) : ℤ)) (Bp i * Bp j)
    (fun j hj => by
      have hne : 2 * c + 1 + 2 * j ≠ 0 := by omega
      refine ⟨by exact_mod_cast lc_le p L _, ?_⟩
      rw [halfPt_add_int, val_half_int hp2 _ hne]
      exact lc_le_val hne)
    (by simp [lc_zero])
    (fun i' c' hc' hne => by
      have hx : c' - c ≠ 0 := sub_ne_zero.mpr hne
      have habs := abs_sub_lt_L n L hL c c' hc i' hc'
      have e : ((c : ℚ) - c') = -(((c' - c : ℤ)) : ℚ) := by push_cast; ring
      rw [e, padicValRat.neg]
      exact ⟨valRat_le_of_abs_lt (p := p) hx habs, (lc_eq_val hx habs).symm.le⟩)
    hP
  have hk := h (-(l : ℤ))
  refine hk.mono ?_
  -- the weight count
  have h1p : 1 < p ^ (L + 1) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hb : 2 * bN n + 1 < p ^ (L + 1) := by simp only [bN] at *; omega
  have ha : ∀ i, 2 * aN n i < p ^ (L + 1) := by
    intro i; have := aN_le_a1 n i; omega
  have hZ := sum_lc_Z_lower hp2 c L n hb
  have hPp := sum_lc_P_upper (p := p) c L n ha
  have hBi := sum_lc_Bp_lower (p := p) c L i (by simp only [Nn] at hi; omega)
  have hBj := sum_lc_Bp_lower (p := p) c L j (by simp only [Nn] at hj; omega)
  have hN := val_normConst (p := p) n
  have hs : ∑ i : Fin 34, ((multiplicity p (2 * aN n i).factorial : ℤ) + L) =
      ∑ i : Fin 34, (multiplicity p (2 * aN n i).factorial : ℤ) + 34 * L := by
    rw [sum_add_distrib]; simp
  rw [hs] at hPp
  rw [hN]
  linarith

theorem smallEntry : SmallEntryProp := by
  intro z n hn p hp hp2 i j
  have := Fact.mk hp
  set L := Nat.log p (10000 * n) with hLdef
  have hL : 10000 * n < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have h4 : 4 * bN n < p ^ (L + 1) := by simp only [bN]; omega
  have he : ratMat n z i j =
      Lam n z (Bp i * Bp j) / (((2 * (i : ℕ)).factorial : ℚ) * ((2 * (j : ℕ)).factorial : ℚ)) :=
    ratMat_entry n z i j
  rw [he, div_eq_mul_inv]
  have hLam : PadicLower p ((multiplicity p (2 * (i : ℕ)).factorial : ℤ) +
      (multiplicity p (2 * (j : ℕ)).factorial : ℤ) - 38 * L - multiplicity p (denZ z))
      (Lam n z (Bp i * Bp j)) := by
    unfold Lam
    apply padicLower_sum; intro c hc
    apply padicLower_sum; intro l _
    have h := ((natChoose_lower (p := p) l).mul
      (kap_small hp2 n L hL c hc i j i.isLt j.isLt l)).mul (W0_lower n L z c hc l h4)
    refine h.mono (le_of_eq ?_)
    rw [show (((l + 4 : ℕ)) : ℤ) = (l : ℤ) + 4 by push_cast; ring]
    ring
  have hinv : PadicLower p (-((multiplicity p (2 * (i : ℕ)).factorial : ℤ) +
      (multiplicity p (2 * (j : ℕ)).factorial : ℤ)))
      ((((2 * (i : ℕ)).factorial : ℚ) * ((2 * (j : ℕ)).factorial : ℚ)))⁻¹ := by
    apply PadicLower.inv
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat]
  refine (hLam.mul hinv).mono ?_
  have : (0 : ℤ) ≤ L := by positivity
  linarith

end Beta38.Arith.LO
