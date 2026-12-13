module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/LocalCount.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.LocalPadic

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Beta38.Arith.LO

open Finset

def lc (p L : ℕ) (x : ℤ) : ℕ := ((Icc 1 L).filter (fun k => (p : ℤ) ^ k ∣ x)).card

theorem lc_le (p L : ℕ) (x : ℤ) : lc p L x ≤ L := by
  unfold lc
  calc _ ≤ (Icc 1 L).card := card_filter_le _ _
    _ = L := by simp

theorem lc_zero (p L : ℕ) : lc p L 0 = L := by
  unfold lc
  rw [filter_true_of_mem (fun k _ => dvd_zero _)]
  simp

theorem lc_one (p : ℕ) (x : ℤ) : lc p 1 x = if (p : ℤ) ∣ x then 1 else 0 := by
  unfold lc
  rw [show Icc 1 1 = ({1} : Finset ℕ) by rfl, filter_singleton]
  split_ifs with h <;> simp_all

theorem sum_lc {ι : Type*} (p : ℕ) (S : Finset ι) (f : ι → ℤ) (L : ℕ) :
    (∑ x ∈ S, (lc p L (f x) : ℤ)) =
      ∑ k ∈ Icc 1 L, ((S.filter (fun x => (p : ℤ) ^ k ∣ f x)).card : ℤ) := by
  unfold lc
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact sum_comm

variable {p : ℕ} [Fact p.Prime]

theorem lc_le_val {L : ℕ} {x : ℤ} (hx : x ≠ 0) : (lc p L x : ℤ) ≤ padicValRat p (x : ℚ) := by
  rw [padicValRat.of_int]
  have h : (Icc 1 L).filter (fun k => (p : ℤ) ^ k ∣ x) ⊆ Icc 1 (padicValInt p x) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    rcases (padicValInt_dvd_iff k x).mp hk.2 with h | h
    · exact absurd h hx
    · exact h
  have := card_le_card h
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  unfold lc
  exact_mod_cast this

theorem val_le_of_abs_lt {L : ℕ} {x : ℤ} (hx : x ≠ 0) (hlt : |x| < (p : ℤ) ^ (L + 1)) :
    padicValInt p x ≤ L := by
  by_contra h
  push Not at h
  have hd : (p : ℤ) ^ (L + 1) ∣ x := (padicValInt_dvd_iff (L + 1) x).mpr (Or.inr h)
  have := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hd)
  omega

theorem valRat_le_of_abs_lt {L : ℕ} {x : ℤ} (hx : x ≠ 0) (hlt : |x| < (p : ℤ) ^ (L + 1)) :
    padicValRat p (x : ℚ) ≤ L := by
  rw [padicValRat.of_int]
  exact_mod_cast val_le_of_abs_lt hx hlt

theorem lc_eq_val {L : ℕ} {x : ℤ} (hx : x ≠ 0) (hlt : |x| < (p : ℤ) ^ (L + 1)) :
    (lc p L x : ℤ) = padicValRat p (x : ℚ) := by
  rw [padicValRat.of_int]
  have hv := val_le_of_abs_lt hx hlt
  have h : (Icc 1 L).filter (fun k => (p : ℤ) ^ k ∣ x) = Icc 1 (padicValInt p x) := by
    ext k
    simp only [mem_filter, mem_Icc, padicValInt_dvd_iff, hx, false_or]
    omega
  unfold lc
  rw [h]
  simp

theorem legendre (N L : ℕ) (hN : N < p ^ (L + 1)) :
    (multiplicity p N.factorial : ℤ) = ∑ k ∈ Icc 1 L, ((N / p ^ k : ℕ) : ℤ) := by
  have hlog : Nat.log p N < L + 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact Nat.log_lt_of_lt_pow h.ne' hN
  rw [multiplicity_factorial hlog, Finset.Ico_add_one_right_eq_Icc]
  push_cast
  rfl

theorem count_dvd_bounds (A v : ℤ) (N r : ℕ) (hr : 0 < r) :
    N / r ≤ ((Ico A (A + N)).filter (fun x => (r : ℤ) ∣ x - v)).card ∧
      ((Ico A (A + N)).filter (fun x => (r : ℤ) ∣ x - v)).card ≤ N / r + 1 := by
  have he : (Ico A (A + N)).filter (fun x => (r : ℤ) ∣ x - v) =
      (Ico A (A + N)).filter (fun x => x ≡ v [ZMOD r]) := by
    apply filter_congr
    intro x _
    rw [Int.modEq_iff_dvd, dvd_sub_comm]
  rw [he]
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hc := Int.Ico_filter_modEq_card A (A + N) hr' v
  set X1 := ⌈(((A + N : ℤ) : ℚ) - v) / ((r : ℤ) : ℚ)⌉ with hX1
  set X0 := ⌈((A : ℚ) - v) / ((r : ℤ) : ℚ)⌉ with hX0
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hsplit : (((A + N : ℤ) : ℚ) - v) / ((r : ℤ) : ℚ) = ((A : ℚ) - v) / ((r : ℤ) : ℚ) + (N : ℚ) / r := by
    push_cast; field_simp; ring
  have h1 := Int.le_ceil ((((A + N : ℤ) : ℚ) - v) / ((r : ℤ) : ℚ))
  have h2 := Int.ceil_lt_add_one ((((A + N : ℤ) : ℚ) - v) / ((r : ℤ) : ℚ))
  have h3 := Int.le_ceil (((A : ℚ) - v) / ((r : ℤ) : ℚ))
  have h4 := Int.ceil_lt_add_one (((A : ℚ) - v) / ((r : ℤ) : ℚ))
  rw [← hX1] at h1 h2
  rw [← hX0] at h3 h4
  rw [hsplit] at h1 h2
  have hlo : ((X1 - X0 : ℤ) : ℚ) > (N : ℚ) / r - 1 := by push_cast; linarith
  have hhi : ((X1 - X0 : ℤ) : ℚ) < (N : ℚ) / r + 1 := by push_cast; linarith
  have h5 := Nat.div_add_mod N r
  have h6 := Nat.mod_lt N hr
  have hq1n : N / r * r ≤ N := Nat.div_mul_le_self N r
  obtain ⟨q, hq⟩ : ∃ q, N / r = q := ⟨_, rfl⟩
  rw [hq] at h5 hq1n ⊢
  have hq1 : (q : ℚ) ≤ (N : ℚ) / r := by
    rw [le_div_iff₀ hrq]; exact_mod_cast hq1n
  have hq2 : (N : ℚ) / r < (q : ℚ) + 1 := by
    rw [div_lt_iff₀ hrq]
    have h7 : N < (q + 1) * r := by nlinarith
    exact_mod_cast h7
  have hA : (q : ℤ) ≤ X1 - X0 := by
    have : ((q : ℤ) : ℚ) < ((X1 - X0 + 1 : ℤ) : ℚ) := by
      rw [Int.cast_natCast]; push_cast at hlo ⊢; linarith
    have : (q : ℤ) < X1 - X0 + 1 := Int.cast_lt.mp this
    omega
  have hB : X1 - X0 ≤ (q : ℤ) + 1 := by
    have : ((X1 - X0 : ℤ) : ℚ) < (((q : ℤ) + 2 : ℤ) : ℚ) := by
      push_cast at hhi ⊢; linarith
    have : X1 - X0 < (q : ℤ) + 2 := Int.cast_lt.mp this
    omega
  constructor
  · have : (q : ℤ) ≤ (((Ico A (A + N)).filter (fun x => x ≡ v [ZMOD r])).card : ℤ) := by
      rw [hc]; exact le_max_of_le_left hA
    exact_mod_cast this
  · have : (((Ico A (A + N)).filter (fun x => x ≡ v [ZMOD r])).card : ℤ) ≤ ((q + 1 : ℕ) : ℤ) := by
      rw [hc]; push_cast
      exact max_le hB (by positivity)
    exact_mod_cast this

theorem count_odd_lo (c : ℤ) (b r : ℕ) (hr : Odd r) :
    (2 * b + 1) / r ≤ ((Icc (-(b : ℤ)) b).filter (fun j => (r : ℤ) ∣ 2 * c + 1 + 2 * j)).card := by
  obtain ⟨h, hh⟩ := hr
  have he : (Icc (-(b : ℤ)) b).filter (fun j => (r : ℤ) ∣ 2 * c + 1 + 2 * j) =
      (Ico (-(b : ℤ)) (-(b : ℤ) + ((2 * b + 1 : ℕ) : ℤ))).filter
        (fun j => (r : ℤ) ∣ j - (-(2 * c + 1) * ((h : ℤ) + 1))) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ico]
    have hrz : (r : ℤ) = 2 * h + 1 := by rw [hh]; push_cast; ring
    constructor
    · rintro ⟨hj, hd⟩
      refine ⟨by push_cast; omega, ?_⟩
      have : j - (-(2 * c + 1) * ((h : ℤ) + 1)) = ((h : ℤ) + 1) * (2 * c + 1 + 2 * j) - j * r := by
        rw [hrz]; ring
      rw [this]
      exact (hd.mul_left _).sub (dvd_mul_left _ _)
    · rintro ⟨hj, hd⟩
      refine ⟨by push_cast at hj; omega, ?_⟩
      have : 2 * c + 1 + 2 * j = 2 * (j - (-(2 * c + 1) * ((h : ℤ) + 1))) - (2 * c + 1) * r := by
        rw [hrz]; ring
      rw [this]
      exact (hd.mul_left _).sub (dvd_mul_left _ _)
  rw [he]
  exact (count_dvd_bounds _ _ _ _ (by omega)).1

end Beta38.Arith.LO
