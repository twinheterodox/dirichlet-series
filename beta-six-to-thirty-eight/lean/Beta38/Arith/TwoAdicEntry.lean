module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/TwoAdicEntry.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.Interfaces
public import Beta38.Arith.TwoAdicLaurent
public import Beta38.Arith.TwoAdicWindow

@[expose] public section

noncomputable section

namespace Beta38.Arith.TwoAdic

open Polynomial BetaIrr.Arith Finset
open scoped LaurentSeries PowerSeries RatFunc

local notation "φ" => algebraMap ℚ[X] (RatFunc ℚ)

def Lg (n : ℕ) : ℕ := Nat.log 2 (6000 * n)

def Abd (n : ℕ) : ℤ := 20000 * n + 150 + 150 * Lg n

def pairF (k : ℕ) : RatFunc ℚ := φ (X - C ((k : ℚ) + 1 / 2)) * φ (X - C (-((k : ℚ) + 1 / 2)))

theorem phi_pair (k : ℕ) : φ (X ^ 2 - C (((k : ℚ) + 1 / 2) ^ 2)) = pairF k := by
  rw [pairF, ← map_mul]
  congr 1
  rw [map_neg, map_pow]
  ring

theorem phi_basisE_comp (i : ℕ) :
    φ ((basisE i : ℚ[X]).comp (X ^ 2)) =
      RatFunc.C (1 / ((2 * i).factorial : ℚ)) * ∏ k ∈ range i, pairF k := by
  rw [basisE, C_mul_comp, Polynomial.prod_comp, map_mul, RatFunc.algebraMap_C, map_prod]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [sub_comp, X_comp, C_comp, phi_pair]

theorem phi_Dpoly (b : ℕ) : φ (Dpoly b) = ∏ m ∈ Icc (-(b : ℤ)) b, φ (X - C (-(m : ℚ))) := by
  rw [Dpoly, map_prod]
  refine prod_congr rfl fun m _ => ?_
  congr 1
  rw [C_neg, sub_neg_eq_add]

theorem phi_Dhpoly (a : ℕ) : φ (Dhpoly a) = ∏ k ∈ range a, pairF k := by
  rw [Dhpoly, map_prod]
  exact prod_congr rfl fun k _ => phi_pair k

theorem testRat_factor (n i j : ℕ) :
    testRat (K := ℚ) n (basisE i * basisE j) =
      RatFunc.C (normConst n) *
        (RatFunc.C (1 / ((2 * i).factorial : ℚ)) * ∏ k ∈ range i, pairF k) *
        (RatFunc.C (1 / ((2 * j).factorial : ℚ)) * ∏ k ∈ range j, pairF k) *
        (∏ m ∈ Icc (-(bN n : ℤ)) (bN n), φ (X - C (-(m : ℚ)))) ^ 5 *
        ∏ r : Fin 34, ∏ k ∈ range (aN n r), (pairF k)⁻¹ := by
  simp only [testRat, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_id]
  rw [mul_comp, map_mul, map_mul, phi_basisE_comp, phi_basisE_comp, numPoly, map_pow, phi_Dpoly,
    denPoly, map_prod]
  simp only [phi_Dhpoly, div_eq_mul_inv, ← prod_inv_distrib]
  ring

theorem tv_le {L R : ℕ} {d : ℤ} (hd : d.natAbs ≤ R) (hL : Nat.log 2 R ≤ L) : tv L d ≤ L := by
  unfold tv
  split_ifs
  · exact le_rfl
  · have h1 := multiplicity_le_nat_log (p := 2) d.natAbs
    have h2 := Nat.log_mono_right (b := 2) hd
    exact_mod_cast h1.trans (h2.trans hL)

theorem padicValRat_int_eq_tv {L : ℕ} {d : ℤ} (hd : d ≠ 0) : padicValRat 2 (d : ℚ) = tv L d := by
  rw [padicValRat.of_int, tv, ite_eq_right hd, padicValInt]

theorem vge_int_tv (L : ℕ) (d : ℤ) : vge 2 (tv L d) (d : ℚ) := by
  intro hd
  have hd' : d ≠ 0 := by exact_mod_cast hd
  rw [padicValRat_int_eq_tv hd']

theorem LSge.lin_int {a t : ℚ} {L R : ℕ} {d : ℤ} (had : a - t = d) (hd : d.natAbs ≤ R)
    (hL : Nat.log 2 R ≤ L) : LSge 2 a L (tv L d) (φ (X - C t)) :=
  LSge.lin (by rw [had]; exact vge_int_tv L d) (tv_le hd hL)

theorem LSge.inv_int {a t : ℚ} {L R : ℕ} {d : ℤ} (had : a - t = d) (hd : d.natAbs ≤ R)
    (hL : Nat.log 2 R ≤ L) : LSge 2 a L (-tv L d) (φ (X - C t))⁻¹ := by
  by_cases h0 : d = 0
  · have hat : t = a := by subst h0; simp at had; linarith
    subst hat
    have : tv L d = L := by simp [tv, h0]
    rw [this]
    exact LSge.inv_self t L
  · have hat : a ≠ t := by
      intro h; apply h0; rw [h, sub_self] at had; exact_mod_cast had.symm
    have hv : padicValRat 2 (a - t) = tv L d := by rw [had]; exact padicValRat_int_eq_tv h0
    rw [← hv]
    exact LSge.inv_ne hat (by rw [hv]; exact tv_le hd hL)

theorem halfPt_sub_pos (c : ℤ) (k : ℕ) : halfPt (K := ℚ) c - ((k : ℚ) + 1 / 2) = ((c - k : ℤ) : ℚ) := by
  rw [halfPt]; push_cast; ring

theorem halfPt_sub_neg (c : ℤ) (k : ℕ) :
    halfPt (K := ℚ) c - -((k : ℚ) + 1 / 2) = ((c + k + 1 : ℤ) : ℚ) := by
  rw [halfPt]; push_cast; ring

theorem LSge.pair {c : ℤ} {L R k : ℕ} (hR : c.natAbs + k + 1 ≤ R) (hL : Nat.log 2 R ≤ L) :
    LSge 2 (halfPt c) L (tv L (c - k) + tv L (c + k + 1)) (pairF k) :=
  (LSge.lin_int (halfPt_sub_pos c k) (by omega) hL).mul
    (LSge.lin_int (halfPt_sub_neg c k) (by omega) hL)

theorem LSge.pair_inv {c : ℤ} {L R k : ℕ} (hR : c.natAbs + k + 1 ≤ R) (hL : Nat.log 2 R ≤ L) :
    LSge 2 (halfPt c) L (-(tv L (c - k) + tv L (c + k + 1))) (pairF k)⁻¹ := by
  rw [pairF, mul_inv, neg_add]
  exact (LSge.inv_int (halfPt_sub_pos c k) (by omega) hL).mul
    (LSge.inv_int (halfPt_sub_neg c k) (by omega) hL)

theorem vge_half_odd (e : ℤ) : vge 2 (-1) ((e : ℚ) + 1 / 2) := by
  intro _
  have h : ((e : ℚ) + 1 / 2) = ((2 * e + 1 : ℤ) : ℚ) * (2 : ℚ)⁻¹ := by push_cast; ring
  have hodd : (2 * e + 1 : ℤ) ≠ 0 := by omega
  rw [h, padicValRat.mul (by exact_mod_cast hodd) (by norm_num), padicValRat.inv, padicValRat.of_int]
  have h0 : padicValInt 2 (2 * e + 1) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    omega
  rw [h0]
  have : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    exact_mod_cast this
  rw [this]; norm_num

theorem LSge.numFactor (c m : ℤ) (L : ℕ) : LSge 2 (halfPt c) L (-1) (φ (X - C (-(m : ℚ)))) := by
  refine LSge.lin ?_ (by omega)
  have : halfPt (K := ℚ) c - -(m : ℚ) = ((c + m : ℤ) : ℚ) + 1 / 2 := by rw [halfPt]; push_cast; ring
  rw [this]
  exact vge_half_odd _

theorem vge_inv_factorial (N : ℕ) : vge 2 (-(multiplicity 2 N.factorial : ℤ)) (1 / (N.factorial : ℚ)) := by
  rw [one_div, ← padicValRat.of_nat]
  exact vge_inv_self _

theorem vge_normConst (n : ℕ) :
    vge 2 ((∑ r : Fin 34, (multiplicity 2 (2 * aN n r).factorial : ℤ)) - 5 * (2 * bN n + 1))
      (normConst n) := by
  rw [normConst, div_eq_mul_inv, sub_eq_add_neg]
  refine vge_mul (vge_prod _ _ _ fun r _ => ?_) (vge_inv ?_)
  · rw [← padicValRat.of_nat]; exact vge_self
  · rw [padicValRat.pow, padicValRat.of_nat]
    have := legendre_upper (p := 2) (2 * bN n + 1)
    have e : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
    rw [e, one_mul] at this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this ⊢
    linarith

theorem LSge_testRat (n : ℕ) (_hn : 1 ≤ n) (c : ℤ) (hc : c ∈ Ico (-(bN n : ℤ)) (bN n))
    (i j : ℕ) (hi : i < Nn n) (hj : j < Nn n) :
    LSge 2 (halfPt c) (Lg n) (-(20 * (bN n : ℤ) + 124 + 106 * Lg n))
      (testRat (K := ℚ) n (basisE i * basisE j)) := by
  set L := Lg n with hLdef
  set R := 6000 * n with hRdef
  have hL : Nat.log 2 R ≤ L := le_rfl
  have hcb : c.natAbs ≤ bN n := by
    rw [mem_Ico] at hc; unfold bN at hc ⊢; omega
  have hbn : bN n = 1000 * n := rfl
  have hiN : i < 4700 * n := hi
  have hjN : j < 4700 * n := hj
  have haN : ∀ r : Fin 34, aN n r ≤ 557 * n := by
    intro r; unfold aN; apply Nat.mul_le_mul_right
    fin_cases r <;> simp [profileA]
  -- the five factors
  have hN := LSge.const (p := 2) (a := halfPt c) (s := (L : ℤ)) (vge_normConst n)
  have hE : ∀ m : ℕ, m < 4700 * n →
      LSge 2 (halfPt c) L (-(multiplicity 2 (2 * m).factorial : ℤ) +
        ∑ k ∈ range m, (tv L (c - k) + tv L (c + k + 1)))
        (RatFunc.C (1 / ((2 * m).factorial : ℚ)) * ∏ k ∈ range m, pairF k) := by
    intro m hm
    refine (LSge.const (vge_inv_factorial _)).mul (LSge.prod _ _ _ _ _ fun k hk => ?_)
    have := mem_range.mp hk
    exact LSge.pair (R := R) (by omega) hL
  have hD : LSge 2 (halfPt c) L ((5 : ℕ) * ∑ m ∈ Icc (-(bN n : ℤ)) (bN n), (-1 : ℤ))
      ((∏ m ∈ Icc (-(bN n : ℤ)) (bN n), φ (X - C (-(m : ℚ)))) ^ 5) :=
    (LSge.prod _ _ _ _ _ fun m _ => LSge.numFactor c m L).pow 5
  have hden : LSge 2 (halfPt c) L
      (∑ r : Fin 34, ∑ k ∈ range (aN n r), -(tv L (c - k) + tv L (c + k + 1)))
      (∏ r : Fin 34, ∏ k ∈ range (aN n r), (pairF k)⁻¹) := by
    refine LSge.prod _ _ _ _ _ fun r _ => LSge.prod _ _ _ _ _ fun k hk => ?_
    have := mem_range.mp hk
    have := haN r
    exact LSge.pair_inv (R := R) (by omega) hL
  have htot := (((hN.mul (hE i hiN)).mul (hE j hjN)).mul hD).mul hden
  rw [testRat_factor]
  refine htot.mono ?_
  -- the arithmetic
  have hcard : ∑ m ∈ Icc (-(bN n : ℤ)) (bN n), (-1 : ℤ) = -(2 * (bN n : ℤ) + 1) := by
    rw [sum_const, Int.card_Icc, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]
    ring
  rw [hcard]
  have wi := window_lower L c i R (by omega) hL
  have wj := window_lower L c j R (by omega) hL
  have fi := legendre_upper (p := 2) (2 * i)
  have fj := legendre_upper (p := 2) (2 * j)
  have e : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
  rw [e, one_mul] at fi fj
  simp only [Nat.cast_mul, Nat.cast_ofNat] at fi fj
  have hr : ∀ r : Fin 34, -(3 * (L : ℤ) + 3) ≤ (multiplicity 2 (2 * aN n r).factorial : ℤ) +
      ∑ k ∈ range (aN n r), -(tv L (c - k) + tv L (c + k + 1)) := by
    intro r
    have := haN r
    have wu := window_upper L c (aN n r) R (by omega) hL
    have fl := legendre_lower (p := 2) (2 * aN n r)
    rw [e, one_mul, one_mul] at fl
    have hlog : (Nat.log 2 (2 * aN n r) : ℤ) ≤ L := by
      exact_mod_cast (Nat.log_mono_right (by omega)).trans hL
    rw [sum_neg_distrib]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at fl
    linarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin 34))) fun r _ => hr r
  rw [sum_const, card_univ, Fintype.card_fin, sum_add_distrib, nsmul_eq_mul] at hsum
  simp only [Nat.cast_ofNat] at hsum ⊢
  linarith

theorem laurent_vge (n : ℕ) (hn : 1 ≤ n) (c : ℤ) (hc : c ∈ Ico (-(bN n : ℤ)) (bN n)) (l : ℕ)
    (i j : ℕ) (hi : i < Nn n) (hj : j < Nn n) :
    vge 2 (-Abd n) (coeffAt (halfPt c) (-(l : ℤ)) (testRat (K := ℚ) n (basisE i * basisE j))) := by
  refine vge_mono (LSge_testRat n hn c hc i j hi hj (-(l : ℤ))) ?_
  have hl : (0 : ℤ) ≤ l := Nat.cast_nonneg l
  have hL : (0 : ℤ) ≤ Lg n := Nat.cast_nonneg _
  rw [Abd, show (bN n : ℤ) = 1000 * n by simp [bN]]
  nlinarith

end Beta38.Arith.TwoAdic
