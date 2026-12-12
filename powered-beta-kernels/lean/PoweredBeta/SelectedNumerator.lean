module

public import PoweredBeta.Track

@[expose] public section

namespace PoweredBeta

open Finset PowerSeries BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tracked_progression {ι : Type} (L : ℕ) (v : ι → ℤ)
    {s z : ℤ} (hs : localNorm p (s:ℚ) = 1)
    {m : ℕ} (hm : m < p) (hz : s*m+z = (p:ℤ)*z) :
    Tracks p L (fun i ↦ ∏ j ∈ range (L*p), lin p (p*v i + (s*j+z)))
      (fun i ↦ ∏ k ∈ range L, lin 1 (v i + (s*k+z))) := by
  let a (k : ℕ) (i : ι) := ∏ j ∈ range p, lin p (p*v i + (s*↑(k*p+j:ℕ)+z))
  let b (k : ℕ) (i : ι) := lin 1 (v i + (s*k+z))
  have he (k : ℕ) (_ : k ∈ range L) : Tracks p 1 (a k) (b k) := by
    have hx (i : ι) (j : ℕ) : (p:ℤ)*v i + (s*↑(k*p+j:ℕ)+z) =
        s*(j-(m:ℤ))+p*(v i + (s*k+z)) := by
      push_cast
      linear_combination hz
    simp only [a,b,hx]
    exact Tracks.chunk _ hs hm
  have ht := Tracks.prod (range L) a b (fun _ ↦ 1) he
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at ht
  simp only [split_dilation_product]
  exact ht

theorem tracked_pairs (L : ℕ) (w : ℤ) {s z : ℤ} (hs : localNorm p (s:ℚ) = 1)
    {m : ℕ} (hm : m < p) (hz : s*m+z = (p:ℤ)*z) :
    Tracks p (2*L) (fun i : ℕ ↦ ∏ j ∈ range (L*p),
      localMap p (i*p) (pair (480*p) ((↑(p*w+(s*j+z):ℤ)):ℚ)))
      (fun i : ℕ ↦ ∏ k ∈ range L,
        localMap 1 i (pair 480 ((↑(w+(s*k+z):ℤ)):ℚ))) := by
  have hm' := tracked_progression (p := p) (s := -s) (z := -z) L
    (fun i : ℕ ↦ 480-2*(i:ℤ)-w) (by simpa [localNorm] using hs) hm (by linear_combination -hz)
  have hp' := tracked_progression (p := p) (s := s) (z := z) L
    (fun i : ℕ ↦ 480-2*(i:ℤ)+w) hs hm hz
  simp only [map_pair, prod_mul_distrib, two_mul L]
  convert hm'.mul hp' using 1 <;> funext i <;> congr 1 <;>
    apply prod_congr rfl <;> intros <;> congr 1 <;> push_cast <;> ring

theorem tracked_filler (hp : 2 < p) :
    Tracks p 3408 (fun i : ℕ ↦ localMap p (i*p) (filler p))
      (fun i : ℕ ↦ localMap 1 i (filler 1)) := by
  let f (d k i : ℕ) := ∏ j ∈ range (3*k*d), localMap d (i*d) (pair (480*d) (480*(d:ℚ)-2*j))
  have hk (k : ℕ) (_ : k ∈ widths) : Tracks p (2*(3*k)) (f p k) (f 1 k) := by
    have h := tracked_pairs (p := p) (s := -2) (z := 0) (m := 0) (3*k) 480
      (by simpa [localNorm] using localNorm_two hp) (by omega) (by simp)
    simpa only [f, mul_one, Nat.cast_one, Int.cast_add, Int.cast_neg, Int.cast_ofNat,
      Int.cast_mul, Int.cast_zero, Int.cast_natCast, add_zero, neg_mul, mul_comm (p:ℚ) 480,
      sub_eq_add_neg] using h
  have ht := Tracks.prod widths (f p) (f 1) (fun k ↦ 2*(3*k)) hk
  rw [← mul_sum, ← mul_sum, widths_sum, show (2:ℕ)*(3*568) = 3408 by decide] at ht
  simpa only [filler, f, map_prod, mul_one] using ht

theorem tracked_zeros (hp : 2 < p) :
    Tracks p 1600
      (fun i : ℕ ↦ localMap p (i*p) (∏ j ∈ range (800*p+1), pair (480*p) (2*(j:ℚ)+1)))
      (fun i : ℕ ↦ localMap 1 i (∏ j ∈ range 800, pair 480 (2*(j:ℚ)+1))) := by
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have h := tracked_pairs (p := p) (m := m) (s := 2) (z := 1) 800 0
    (by simpa using localNorm_two hp) (by omega) (by omega)
  simp only [mul_zero,zero_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at h
  have hx : Tracks p 0
      (fun i : ℕ ↦ localMap p (i*p) (pair (480*p) (2*((800*p:ℕ):ℚ)+1)))
      (fun _ ↦ 1) := by
    have a := Tracks.unit_factor (p := p) (a := -1) (by simp [localNorm])
      (fun i : ℕ ↦ -1120-2*(i:ℤ))
    have b := Tracks.unit_factor (p := p) (a := 1) (by simp)
      (fun i : ℕ ↦ 2080-2*(i:ℤ))
    have hab := a.mul b
    simp only [one_mul,add_zero] at hab
    rw [show 2*((800*p:ℕ):ℚ)+1 = ((2*↑(800*p:ℕ)+1:ℤ):ℚ) by push_cast; rfl]
    convert hab using 1
    funext i
    rw [map_pair]
    congr 2 <;> push_cast <;> ring
  simp only [prod_range_succ _ (800*p), map_mul, map_prod]
  simpa only [mul_one,add_zero,show (2:ℕ)*800=1600 by decide] using h.mul hx
theorem tracked_numerator (hp : 2 < p) :
    Tracks p 8209 (fun i : ℕ ↦ localMap p (i*p) (numerator p 1))
      (fun i : ℕ ↦ localMap 1 i (numerator 1 0)) := by
  let g (d i : ℕ) := localMap d i (Polynomial.X + Polynomial.C ((480*d:ℕ):ℚ))
  have h (d i : ℕ) : g d i = lin d ((↑(480*d:ℕ):ℤ)-2*i) := by
    simpa only [g, Int.cast_zero,map_zero,add_zero] using map_linear d i (480*d) 0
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
end PoweredBeta
