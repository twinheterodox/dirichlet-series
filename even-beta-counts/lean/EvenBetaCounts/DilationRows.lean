module

public import EvenBetaCounts.DilationPoles

@[expose] public section

namespace EvenBetaCounts

open PowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {B r S E J : ℕ}

theorem localNorm_sub_lt {a b : ℚ} (ha : localNorm p a < 1) (hb : localNorm p b < 1) :
    localNorm p (a-b) < 1 := by
  rw [sub_eq_add_neg]
  exact (localNorm_add _ _).trans_lt (max_lt ha (by simpa [localNorm] using hb))

theorem localNorm_of_close {a b : ℚ} (h : localNorm p (a-b) < 1)
    (hb : localNorm p b ≤ 1) : localNorm p a ≤ 1 := by
  simpa only [sub_add_cancel] using ((localNorm_add _ _).trans (max_le h.le hb))

theorem dilatedCoeff_scale (p : ℕ) [Fact p.Prime] (hE : E+1 ≤ S) (j : Fin S) (x : ℚ) :
    (p : ℚ)^(S-(E+1)) * x = (p : ℚ)^(S-j.val) * dilatedCoeff p E j.val x := by
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [dilatedCoeff, pow_sub₀ _ hn hE, pow_sub₀ _ hn j.isLt.le]
  field_simp

structure DilationData (p S E : ℕ) [Fact p.Prime] (c : Pole p → Fin S → ℚ)
    (d : Pole 1 → Fin S → ℚ) (u : ℚ) : Prop where
  unit : localNorm p u = 1
  bound : ∀ i j, localNorm p (dilatedCoeff p E j.val (c i j)) ≤ 1
  interior : ∀ i : Pole p, i.val ≠ 0 → i.val < p → ∀ j : Fin S,
    localNorm p (dilatedCoeff p E j.val (c i j)) < 1
  last : ∀ j : Fin S,
    localNorm p (dilatedCoeff p E j.val (c (Fin.last p) j) - u * d 1 j) < 1

theorem dilation_data (hB : 0 < B) (hp : 4 < p) (hpB : B < p)
    (hmod : p ≡ 1 [MOD 4 * B.factorial]) (z : Fin (J+1) → ℤ) (hE : 2*J+1+1 < S)
    {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ}
    (hc : IsPoleExpansion B r S p ((homogeneousMultiplier J z p).map (Int.castRingHom ℚ)) c)
    (hd : IsPoleExpansion B r S 1 ((homogeneousMultiplier J z 1).map (Int.castRingHom ℚ)) d) :
    ∃ u : ℚ, DilationData p S (2*J+1) c d u := by
  obtain ⟨u, hu, hz⟩ := dilation_zero hB hp hpB hmod z hc hd
  have hmid := dilation_interior hp hB hE _ hc
  have href {n : ℕ} (hn : Odd n) {a : Pole n → Fin S → ℚ}
      (ha : IsPoleExpansion B r S n ((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)) a)
      (j : Fin S) : a (Fin.last n) j = (-1 : ℚ)^(S-j.val) * a 0 j := by
    have hw (t : ℚ) : ((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)).eval
        (-4*(n:ℚ)-t) = -((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)).eval t := by
      rw [Polynomial.eval_map, Polynomial.eval_map, homogeneousMultiplier_reflect]
    simpa using poleExpansion_reflect hn hw ha 0 j
  have hl (j : Fin S) : localNorm p (dilatedCoeff p (2*J+1) j.val (c (Fin.last p) j) -
      u * d 1 j) < 1 := by
    have he : dilatedCoeff p (2*J+1) j.val (c (Fin.last p) j) - u * d 1 j =
        (-1 : ℚ)^(S-j.val) * (dilatedCoeff p (2*J+1) j.val (c 0 j) - u * d 0 j) := by
      rw [href ((Fact.out : p.Prime).odd_of_ne_two (by omega)) hc j,
        show (1 : Pole 1) = Fin.last 1 by decide, href odd_one hd j]
      unfold dilatedCoeff
      ring
    rw [he, localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, one_mul]
    exact hz j
  refine ⟨u, hu, ?_, hmid, hl⟩
  intro i j
  have hd' (a : Pole 1) : localNorm p (u * d a j) ≤ 1 := by
    rw [localNorm_mul, hu, one_mul]
    exact localNorm_at_one hp hB _ hd a j
  by_cases h₀ : i.val = 0
  · rw [show i = 0 from Fin.ext h₀]
    exact localNorm_of_close (hz j) (hd' _)
  by_cases h₁ : i.val = p
  · rw [show i = Fin.last p from Fin.ext h₁]
    exact localNorm_of_close (hl j) (hd' _)
  exact (hmid i h₀ (by omega) j).le

namespace DilationData

variable {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ} {u : ℚ}

theorem rho (h : DilationData p S E c d u) (hE : E+1 ≤ S) (i : ℕ) :
    localNorm p ((p : ℚ)^(S-(E+1)) * ∑ a, poleCoeff c i a) < 1 := by
  rw [mul_sum]
  apply localNorm_sum_lt_one
  intro a _
  unfold poleCoeff
  split
  · next hi =>
      let j : Fin S := ⟨S-i, by omega⟩
      rw [dilatedCoeff_scale p hE j]
      apply localNorm_mul_lt _ (h.bound a j)
      rw [localNorm_pow]
      exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self (Nat.sub_pos_of_lt j.isLt).ne'
  · simp

end DilationData

private theorem split_dilation_sum (f : ℕ → ℚ) (b p : ℕ) :
    ∑ j ∈ range (p*b), f j = ∑ i ∈ range b, ∑ j ∈ range p, f (i*p+j) := by
  rw [Nat.mul_comm]
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem localNorm_grid_ratio {b w k : ℕ} (hb : 4*b < p) (hw : 0 < w) (hw' : w ≤ 4)
    (hk : k < p*b) : localNorm p ((p : ℚ) / (4*k+w)) ≤ 1 := by
  let m := 4*k+w
  have hm : 0 < m := by unfold m; omega
  have hmp : m < p*p := by
    have h := Nat.mul_lt_mul_of_pos_left hb (Fact.out : p.Prime).pos
    rw [Nat.mul_left_comm p 4] at h
    unfold m
    omega
  rw [show 4*(k : ℚ)+w = (m : ℚ) by unfold m; push_cast; rfl]
  by_cases hd : p ∣ m
  · obtain ⟨a, ha⟩ := hd
    have ha' : a < p := Nat.lt_of_mul_lt_mul_left (ha ▸ hmp)
    have ha₀ : 0 < a := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at ha; omega
    rw [ha, Nat.cast_mul, div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) _, ← one_div, localNorm_div, localNorm_one, localNorm_small ha₀ ha', div_one]
  · rw [localNorm_div, localNorm_nat_unit hd, div_one]
    exact localNorm_nat _

private theorem grid_term_scale (hE : E+1 ≤ S) (j : Fin S) (x : ℚ) (p : ℕ)
    [Fact p.Prime] (t : ℚ) :
    (p : ℚ)^(S-(E+1)) * x * (1 / t^(S-j.val)) =
      dilatedCoeff p E j.val x * ((p : ℚ)/t)^(S-j.val) := by
  rw [dilatedCoeff_scale p hE j, div_pow]
  ring

private theorem dilation_grid_chunk {b w i e : ℕ} {x y : ℚ} (hp : 4 < p) (hb : 4*b < p)
    (hw : 0 < w) (hw' : w ≤ 4) (hi : i < b) (he : 0 < e) (hmod : p ≡ 1 [MOD 4])
    (hx : localNorm p x ≤ 1) (hxy : localNorm p (x-y) < 1) :
    localNorm p ((∑ j ∈ range p, x * ((p : ℚ)/(4*((i*p+j : ℕ) : ℚ)+w))^e) -
      y * (1 / (4*(i:ℚ)+w)^e)) < 1 := by
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp hmod.symm
  let m := w*v
  have hm : m < p := (Nat.mul_le_mul_right v hw').trans_lt (by omega)
  have hmw : 4 * (m : ℚ) + w = (p : ℚ) * w := by
    have hq : (p : ℚ) = 4*v+1 := by exact_mod_cast (show p = 4*v+1 by omega)
    rw [hq]
    unfold m
    push_cast
    ring
  have hsplit (j : ℕ) : 4*((i*p+j : ℕ) : ℚ)+w =
      4*((j:ℚ)-m)+(p:ℚ)*(4*(i:ℚ)+w) := by
    push_cast
    linear_combination hmw
  let f (j : ℕ) := x * ((p : ℚ)/(4*((i*p+j : ℕ) : ℚ)+w))^e
  have hf : f m = x * (1 / (4*(i:ℚ)+w)^e) := by
    unfold f
    rw [hsplit, sub_self, mul_zero, zero_add, div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) _,
      inv_pow, one_div]
  change localNorm p ((∑ j ∈ range p, f j) - _) < 1
  rw [← add_sum_erase _ f (mem_range.mpr hm), add_comm, add_sub_assoc, hf, ← sub_mul]
  refine (localNorm_add _ _).trans_lt (max_lt (localNorm_sum_lt_one _ _ ?_)
    (localNorm_mul_lt hxy ?_))
  · intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    have hn : localNorm p (4*((i*p+j : ℕ) : ℚ)+w) = 1 := by
      rw [hsplit]
      apply localNorm_unit_add
      · rw [localNorm_mul, localNorm_four hp, localNorm_diff_unit hm (mem_range.mp hj) hne, one_mul]
      · apply localNorm_mul_lt localNorm_self
        exact_mod_cast localNorm_nat (p := p) (4*i+w)
    unfold f
    rw [mul_comm]
    apply localNorm_mul_lt _ hx
    rw [localNorm_pow, localNorm_div, hn, div_one]
    exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self he.ne'
  · have hn : localNorm p (4*(i:ℚ)+w) = 1 := by
      exact_mod_cast localNorm_small (p := p) (n := 4*i+w) (by omega) (by omega)
    rw [localNorm_div, localNorm_one, localNorm_pow, hn, one_pow, div_one]

def packetSum (t e w : ℕ) : ℚ := ∑ k ∈ range t, 1 / (4*(k:ℚ)+w)^e

namespace DilationData

variable {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ} {u : ℚ}

theorem interior_sum (h : DilationData p S E c d u) (hE : E+1 ≤ S) {b w : ℕ} (hb : 4*b < p)
    (hw : 0 < w) (hw' : w ≤ 4) (i : Fin p) (j : Fin S) :
    localNorm p ((p : ℚ)^(S-(E+1)) * c i.castSucc j *
      packetSum (i.val*b) (S-j.val) w) < 1 := by
  by_cases h₀ : i.val = 0
  · simp [packetSum, h₀]
  rw [packetSum, mul_sum]
  apply localNorm_sum_lt_one
  intro k hk
  rw [grid_term_scale hE j]
  apply localNorm_mul_lt (h.interior i.castSucc h₀ i.isLt j)
  rw [localNorm_pow]
  exact pow_le_one₀ (localNorm_nonneg _)
    (localNorm_grid_ratio hb hw hw' ((mem_range.mp hk).trans_le (Nat.mul_le_mul_right b i.isLt.le)))

theorem last_sum (h : DilationData p S E c d u) (hE : E+1 ≤ S) {b w : ℕ} (hp : 4 < p)
    (hb : 4*b < p) (hmod : p ≡ 1 [MOD 4]) (hw : 0 < w) (hw' : w ≤ 4) (j : Fin S) :
    localNorm p ((p : ℚ)^(S-(E+1)) * c (Fin.last p) j * packetSum (p*b) (S-j.val) w -
      u * d 1 j * packetSum b (S-j.val) w) < 1 := by
  rw [packetSum, packetSum, mul_sum, split_dilation_sum, mul_sum, ← sum_sub_distrib]
  apply localNorm_sum_lt_one
  intro i hi
  simp only [grid_term_scale hE j]
  exact dilation_grid_chunk hp hb hw hw' (mem_range.mp hi) (Nat.sub_pos_of_lt j.isLt)
    hmod (h.bound _ j) (h.last j)

theorem row (h : DilationData p S E c d u) (hE : E+1 ≤ S) {b : ℕ} (hp : 4 < p)
    (hb : 4*b < p) (hmod : p ≡ 1 [MOD 4]) :
    localNorm p ((p : ℚ)^(S-(E+1)) * rowConstant b c - u * rowConstant b d) < 1 := by
  let F {n : ℕ} (a : Pole n → Fin S → ℚ) (i : Pole n) (j : Fin S) :=
    (b : ℚ)^(S-j.val) * a i j *
      (packetSum (i.val*b) (S-j.val) 1 - packetSum (i.val*b) (S-j.val) 3)
  have hr {n : ℕ} (a : Pole n → Fin S → ℚ) : rowConstant b a = -∑ i, ∑ j, F a i j := by
    simp only [rowConstant, packetConstant, F, packetSum, sum_sub_distrib, Nat.cast_one, Nat.cast_ofNat]
  have hd : rowConstant b d = -∑ j, F d 1 j := by
    rw [hr, Fin.sum_univ_two]
    have hzero (j : Fin S) : F d 0 j = 0 := by simp [F, packetSum]
    simp only [hzero, sum_const_zero, zero_add]
  rw [hd, hr, Fin.sum_univ_castSucc, mul_neg, mul_neg, ← neg_sub_neg, neg_neg, neg_neg]
  rw [show ∀ x y : ℚ, y - x = -(x-y) from fun _ _ ↦ by ring]
  have hn (x : ℚ) : localNorm p (-x) = localNorm p x := by simp [localNorm]
  rw [hn, mul_add, add_sub_assoc]
  refine (localNorm_add _ _).trans_lt (max_lt ?_ ?_)
  · rw [mul_sum]
    apply localNorm_sum_lt_one
    intro i _
    rw [mul_sum]
    apply localNorm_sum_lt_one
    intro j _
    have hh := localNorm_sub_lt (h.interior_sum hE hb (w := 1) (by decide) (by decide) i j)
      (h.interior_sum hE hb (w := 3) (by decide) (by decide) i j)
    convert localNorm_mul_lt hh (show localNorm p ((b : ℚ)^(S-j.val)) ≤ 1 by
      rw [localNorm_pow]; exact pow_le_one₀ (localNorm_nonneg _) (localNorm_nat _)) using 2
    simp only [F, Fin.val_castSucc]
    ring
  · rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply localNorm_sum_lt_one
    intro j _
    have hh := localNorm_sub_lt (h.last_sum hE hp hb hmod (w := 1) (by decide) (by decide) j)
      (h.last_sum hE hp hb hmod (w := 3) (by decide) (by decide) j)
    convert localNorm_mul_lt hh (show localNorm p ((b : ℚ)^(S-j.val)) ≤ 1 by
      rw [localNorm_pow]; exact pow_le_one₀ (localNorm_nonneg _) (localNorm_nat _)) using 2
    simp only [F, Fin.val_last, Fin.val_one, one_mul]
    ring

end DilationData

end

end EvenBetaCounts
