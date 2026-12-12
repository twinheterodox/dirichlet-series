module

public import PoweredBeta.SelectedNumerator
public import FifteenBeta.Kernel

@[expose] public section

namespace FifteenBeta

open PoweredBeta (pair localMap map_pair map_linear Tracks tracked_progression lin localNorm_two)

open Finset PowerSeries BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tracked_pairs (L : ℕ) (w : ℤ) {s z : ℤ} (hs : localNorm p (s:ℚ) = 1)
    {m : ℕ} (hm : m < p) (hz : s*m+z = (p:ℤ)*z) :
    Tracks p (2*L) (fun i : ℕ ↦ ∏ j ∈ range (L*p),
      localMap p (i*p) (pair (96*p) ((↑(p*w+(s*j+z):ℤ)):ℚ)))
      (fun i : ℕ ↦ ∏ k ∈ range L,
        localMap 1 i (pair 96 ((↑(w+(s*k+z):ℤ)):ℚ))) := by
  have hm' := tracked_progression (p := p) (s := -s) (z := -z) L
    (fun i : ℕ ↦ 96-2*(i:ℤ)-w) (by simpa [localNorm] using hs) hm (by linear_combination -hz)
  have hp' := tracked_progression (p := p) (s := s) (z := z) L
    (fun i : ℕ ↦ 96-2*(i:ℤ)+w) hs hm hz
  simp only [map_pair, prod_mul_distrib, two_mul L]
  convert hm'.mul hp' using 1 <;> funext i <;> congr 1 <;>
    apply prod_congr rfl <;> intros <;> congr 1 <;> push_cast <;> ring

theorem tracked_filler (hp : 2 < p) :
    Tracks p 930 (fun i : ℕ ↦ localMap p (i*p) (filler p))
      (fun i : ℕ ↦ localMap 1 i (filler 1)) := by
  let f (d k i : ℕ) := ∏ j ∈ range (k*d), localMap d (i*d) (pair (96*d) (96*(d:ℚ)-2*j))
  have hk (k : ℕ) (_ : k ∈ widths) : Tracks p (2*k) (f p k) (f 1 k) := by
    have h := tracked_pairs (p := p) (s := -2) (z := 0) (m := 0) k 96
      (by simpa [localNorm] using localNorm_two hp) (by omega) (by simp)
    simpa only [f, mul_one, Nat.cast_one, Int.cast_add, Int.cast_neg, Int.cast_ofNat,
      Int.cast_mul, Int.cast_zero, Int.cast_natCast, add_zero, neg_mul, mul_comm (p:ℚ) 96,
      sub_eq_add_neg] using h
  have ht := Tracks.prod widths (f p) (f 1) (fun k ↦ 2*k) hk
  rw [← mul_sum, widths_sum, show (2:ℕ)*(465) = 930 by decide] at ht
  simpa only [filler, f, map_prod, mul_one] using ht

theorem tracked_zeros (hp : 2 < p) :
    Tracks p 240
      (fun i : ℕ ↦ localMap p (i*p) (∏ j ∈ range (120*p+1), pair (96*p) (2*(j:ℚ)+1)))
      (fun i : ℕ ↦ localMap 1 i (∏ j ∈ range 120, pair 96 (2*(j:ℚ)+1))) := by
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have h := tracked_pairs (p := p) (m := m) (s := 2) (z := 1) 120 0
    (by simpa using localNorm_two hp) (by omega) (by omega)
  simp only [mul_zero,zero_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at h
  have hx : Tracks p 0
      (fun i : ℕ ↦ localMap p (i*p) (pair (96*p) (2*((120*p:ℕ):ℚ)+1)))
      (fun _ ↦ 1) := by
    have a := Tracks.unit_factor (p := p) (a := -1) (by simp [localNorm])
      (fun i : ℕ ↦ -144-2*(i:ℤ))
    have b := Tracks.unit_factor (p := p) (a := 1) (by simp)
      (fun i : ℕ ↦ 336-2*(i:ℤ))
    have hab := a.mul b
    simp only [one_mul,add_zero] at hab
    rw [show 2*((120*p:ℕ):ℚ)+1 = ((2*↑(120*p:ℕ)+1:ℤ):ℚ) by push_cast; rfl]
    convert hab using 1
    funext i
    rw [map_pair]
    congr 2 <;> push_cast <;> ring
  simp only [prod_range_succ _ (120*p), map_mul, map_prod]
  simpa only [mul_one,add_zero,show (2:ℕ)*120=240 by decide] using h.mul hx
theorem tracked_numerator (hp : 2 < p) :
    Tracks p 1651 (fun i : ℕ ↦ localMap p (i*p) (numerator p 1))
      (fun i : ℕ ↦ localMap 1 i (numerator 1 0)) := by
  let g (d i : ℕ) := localMap d i (Polynomial.X + Polynomial.C ((96*d:ℕ):ℚ))
  have h (d i : ℕ) : g d i = lin d ((↑(96*d:ℕ):ℤ)-2*i) := by
    simpa only [g, Int.cast_zero,map_zero,add_zero] using map_linear d i (96*d) 0
  have hc : Tracks p 1 (fun i : ℕ ↦ g p (i*p)) (fun i ↦ g 1 i) := by
    apply Tracks.exact_scale
    intro i
    rw [h,h,pow_one,← Tracks.lin_scale]
    congr 1
    push_cast
    ring
  have ht := (hc.mul ((tracked_zeros hp).pow 3)).mul (tracked_filler hp)
  simp only [numerator, map_mul, map_pow, mul_one, add_zero]
  exact ht

end
end FifteenBeta
