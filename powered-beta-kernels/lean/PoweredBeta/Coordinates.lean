module

public import PoweredBeta.Criterion
public import BetaIrrational.I3.Concrete.Expansion

@[expose] public section
noncomputable section
namespace PoweredBeta
open Polynomial Finset BetaIrr BetaIrr.I3 BetaCommon

/-- Pass from odd integers to the original half-integral pole coordinates. -/
def substOdd : ℚ[X] →+* ℚ[X] := (C 2 * X + C 1 : ℚ[X]).compRingHom

theorem odd_X : substOdd X = C 2 * X + C 1 := X_comp
theorem odd_C (a : ℚ) : substOdd (C a) = C a := C_comp

theorem odd_zeros (m : ℕ) :
    substOdd (∏ j ∈ range (800*(m+1)+1), pair (nOf m) (2*(j:ℚ)+1)) =
      (2 : ℚ[X])^(1600*(m+1)+2) * ∏ l ∈ Zset m, (X - C (l:ℚ)) := by
  let f (j : ℕ) : ℤ := j - 240*((m:ℤ)+1)
  let g (j : ℕ) : ℤ := -1 - j - 240*((m:ℤ)+1)
  let s := range (800*(m+1)+1)
  have hi : Zset m = s.image f ∪ s.image g := by
    ext l
    simp only [Zset, mem_Icc, mem_union, mem_image, s, mem_range, f, g]
    constructor
    · intro hl
      by_cases h : -240*((m:ℤ)+1) ≤ l
      · left; exact ⟨(l + 240*((m:ℤ)+1)).toNat, by omega, by omega⟩
      · right; exact ⟨(-1 - l - 240*((m:ℤ)+1)).toNat, by omega, by omega⟩
    · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> omega
  have hd : Disjoint (s.image f) (s.image g) := by
    rw [disjoint_left]
    intro l hl hl'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    obtain ⟨j,_,h⟩ := mem_image.mp hl'
    unfold f g at h; omega
  rw [← card_Zset, ← prod_const, ← prod_mul_distrib, hi, prod_union hd,
    prod_image (show Set.InjOn f ↑s from fun a _ b _ h ↦ by unfold f at h; omega),
    prod_image (show Set.InjOn g ↑s from fun a _ b _ h ↦ by unfold g at h; omega),
    ← prod_mul_distrib, map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  simp only [pair, map_mul, map_sub, map_add, odd_X, odd_C, f, g, nOf]
  push_cast
  simp only [map_add, map_mul, map_sub, map_neg, map_natCast, map_ofNat, map_one]
  ring

theorem odd_numerator (m : ℕ) :
    substOdd (numerator (m+1) 1) =
    2^(4800*(m+1)+6) * Npoly m * substOdd (filler (m+1)) := by
  change substOdd ((X + C (nOf m : ℚ)) *
    (∏ j ∈ range (800*(m+1)+1), pair (nOf m) (2*(j:ℚ)+1))^3 * _) = _
  rw [map_mul, map_mul, map_add, odd_X, odd_C, map_pow, odd_zeros, mul_pow, ← pow_mul,
    show (1600*(m+1)+2)*3 = 4800*(m+1)+6 by omega, Npoly, prod_pow, map_add]
  rw [add_right_comm (C 2 * X), mul_left_comm _ (2 ^ _), add_assoc]

def oddFactor (k : ℕ) : ℚ[X] := X - C (-2*(k:ℚ))

theorem complement (n a : ℕ) (ha : 2*a ≤ n) :
    (∏ j ∈ range a, pair n ((n:ℚ)-2*j)) * (∏ k ∈ Icc a (n-a), oddFactor k) =
      ∏ k ∈ range (n+1), oddFactor k := by
  have he (j : ℕ) (hj : j ∈ range a) :
      pair n ((n:ℚ)-2*j) = oddFactor j * oddFactor (n-j) := by
    rw [mem_range] at hj
    unfold oddFactor pair
    rw [Nat.cast_sub (show j ≤ n by omega)]
    simp only [map_mul, map_sub, map_neg, map_ofNat]
    ring
  have ht : ∏ j ∈ range a, oddFactor (n-j) = ∏ j ∈ Icc (n-a+1) n, oddFactor j := by
    refine prod_bij (fun j _ ↦ n-j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · simp only [mem_range, mem_Icc]; intros; omega
    · simp only [mem_range]; intros; omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨n-j, mem_range.mpr (by omega), by omega⟩
  rw [prod_congr rfl he, prod_mul_distrib, ht, mul_right_comm,
    ← prod_union (by rw [disjoint_left]; simp only [mem_range,mem_Icc]; intros; omega),
    ← prod_union (by rw [disjoint_left]; simp only [mem_union,mem_range,mem_Icc]; intros; omega)]
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [mem_range,mem_union,mem_Icc]; omega

def inner : List ℕ := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46]

theorem uniform_den (m : ℕ) : denominator 35 (nOf m) =
    filler (m+1) * ∏ k ∈ range (nOf m+1), oddFactor k ^ Bk m k := by
  let U := range (nOf m + 1)
  let w (k : ℕ) := ∏ j ∈ blk m (k,1), oddFactor j
  have hb : (∏ k ∈ range (nOf m+1), oddFactor k ^ Bk m k) =
      (∏ k ∈ U, oddFactor k)^8 * ∏ k ∈ widths, w k := by
    have he : blk m (0,8) = U := by
      ext k; simp [blk, U]
    rw [← prod_blocks, show blocks = (0,8) :: inner.map (fun k ↦ (k,1)) by rfl,
      List.map_cons, List.prod_cons, he, List.map_map,
      show widths = inner.toFinset by decide, List.prod_toFinset _ (show inner.Nodup by decide)]
    simp only [Function.comp_def, pow_one, w]
  have hv : denominator 35 (nOf m) = (∏ k ∈ U, oddFactor k)^35 := by
    exact (Fin.prod_univ_eq_prod_range (fun k ↦ oddFactor k ^ 35) (nOf m + 1)).trans (prod_pow _ _ _)
  rw [hv, hb, mul_left_comm, filler, ← prod_mul_distrib]
  have hc (k : ℕ) (hk : k ∈ widths) :
      (∏ j ∈ range (3*k*(m+1)), pair (480*(m+1)) (480*((m+1:ℕ):ℚ)-2*j)) * w k =
        ∏ j ∈ U, oddFactor j := by
    have hk' := (show ∀ k ∈ widths, k ≤ 46 by decide) k hk
    have ha : 2*(3*k*(m+1)) ≤ nOf m := by
      unfold nOf; nlinarith
    simpa only [w, blk, U, nOf, Nat.cast_mul, Nat.cast_ofNat] using complement (nOf m) _ ha
  rw [prod_congr rfl hc, prod_const, widths_card, ← pow_add]

theorem odd_den (m : ℕ) : substOdd (denominator 35 (nOf m)) =
    substOdd (filler (m+1)) * (2^(13392*(m+1)+35) * Dpoly m) := by
  have ht (k : ℕ) : substOdd (oddFactor k) = 2 * (X - C (cen k)) := by
    rw [oddFactor, map_sub, odd_X, odd_C, cen, map_sub, map_neg, map_mul, map_neg, map_ofNat]
    have hh : C (1/2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    rw [map_one]
    linear_combination -hh
  simp only [uniform_den, map_mul, map_prod, map_pow, ht, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, sum_Bk, Dpoly, PF.den]

def H (m : ℕ) := 8592*(m+1)+29

theorem cross (m : ℕ) :
    2^(H m) * substOdd (numerator (m+1) 1) * Dpoly m =
    Npoly m * substOdd (denominator 35 (nOf m)) := by
  rw [odd_numerator, odd_den, show 13392*(m+1)+35 = H m + (4800*(m+1)+6) by unfold H; omega,
    pow_add _ (H m)]
  exact (show ∀ a b c d e : ℚ[X], a * (b*c*d) * e = c * (d * (a*b*e)) from
    fun a b c d e ↦ by ring) _ _ _ _ _

end PoweredBeta
