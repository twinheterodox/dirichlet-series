module

public import PoweredBeta.Integral
public import PoweredBeta.Kernel

@[expose] public section

namespace PoweredBeta

open PowerSeries Finset BetaCommon
noncomputable section

def lin (p : ℕ) (a : ℤ) : PowerSeries ℚ := C (a:ℚ) + C (p:ℚ) * X

variable {p : ℕ} [Fact p.Prime]

theorem lin_integral (a : ℤ) : Integral p (lin p a) :=
  Integral.linear (localNorm_int _) (localNorm_nat _)

theorem lin_div {a : ℤ} (h : (p:ℤ) ∣ a) : DivSeries p 1 (lin p a) := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨C (b:ℚ) + C (1:ℚ) * X, Integral.linear (localNorm_int _) (by simp), ?_⟩
  simp only [lin, Int.cast_mul, Int.cast_natCast, map_mul, pow_one, map_one]
  ring

set_option maxHeartbeats 900000 in
theorem progression_div (v s : ℤ) (hs : (s : ZMod p) ≠ 0) (L : ℕ) :
    DivSeries p L (∏ i ∈ range (L*p), lin p (v+s*i)) := by
  rw [split_dilation_product]
  have chunk (i : ℕ) (_ : i ∈ range L) :
      DivSeries p 1 (∏ j ∈ range p, lin p (v+s*(↑(i*p+j:ℕ)))) := by
    let w : ZMod p := -v / (s : ZMod p)
    have hh : (p:ℤ) ∣ v + s * ↑(i*p+w.val : ℕ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      dsimp only [w]
      field_simp
      ring
    rw [← mul_prod_erase _ _ (mem_range.mpr (ZMod.val_lt w))]
    simpa only [add_zero] using (lin_div hh).mul (DivSeries.zero
      (Integral.prod ((range p).erase w.val) (fun j ↦ lin p (v+s*↑(i*p+j:ℕ)))
        (fun _ _ ↦ lin_integral _)))
  simpa only [sum_const, card_range, smul_eq_mul, mul_one] using DivSeries.prod (range L)
    (fun i ↦ ∏ j ∈ range p, lin p (v+s*↑(i*p+j:ℕ))) (fun _ ↦ 1) chunk

def localMap (p : ℕ) (i : ℕ) : Polynomial ℚ →+* PowerSeries ℚ :=
  (rescale (p:ℚ)).comp (atPoint (-2*(i:ℚ)))

omit [Fact p.Prime] in
theorem map_linear (p i n : ℕ) (z : ℤ) :
    localMap p i (Polynomial.X + Polynomial.C (n:ℚ) + Polynomial.C (z:ℚ)) =
    lin p ((n:ℤ) - 2*i + z) := by
  have he : Polynomial.X + Polynomial.C (n:ℚ) + Polynomial.C (z:ℚ) =
      Polynomial.X - Polynomial.C (-((n:ℚ)+z)) := by rw [map_neg, sub_neg_eq_add, map_add, add_assoc]
  rw [he, localMap, RingHom.comp_apply, atPoint_linear, map_add, rescale_X, rescale_constant,
    lin, add_comm]
  congr 2
  push_cast
  ring

omit [Fact p.Prime] in
theorem map_pair (p i n : ℕ) (z : ℤ) :
    localMap p i (pair n (z:ℚ)) =
      lin p ((n:ℤ) - 2*i + -z) * lin p ((n:ℤ) - 2*i + z) := by
  rw [pair, map_mul, sub_eq_add_neg, ← map_neg, ← Int.cast_neg, map_linear, map_linear]

theorem pair_progression (hp : 2 < p) (i n L : ℕ) (z s : ℤ) (hs : s = 2 ∨ s = -2) :
    DivSeries p (2*L)
      (∏ j ∈ range (L*p), localMap p i (pair n ((↑(z+s*j:ℤ)):ℚ))) := by
  have hn : (2 : ZMod p) ≠ 0 := by
    have : ¬ p ∣ 2 := fun h ↦ (Nat.not_le.mpr hp) (Nat.le_of_dvd (by decide) h)
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp this)
  have h : (s : ZMod p) ≠ 0 := by rcases hs with rfl|rfl <;> simpa using hn
  have he := (progression_div ((n:ℤ)-2*i-z) (-s) (by rw [Int.cast_neg]; exact neg_ne_zero.mpr h) L).mul
    (progression_div ((n:ℤ)-2*i+z) s h L)
  simp only [map_pair, prod_mul_distrib]
  rw [two_mul]
  convert he using 1
  congr 1 <;> apply prod_congr rfl <;> intros <;> congr 1 <;> ring

end
end PoweredBeta
