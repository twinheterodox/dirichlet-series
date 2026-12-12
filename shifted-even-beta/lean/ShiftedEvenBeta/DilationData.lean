module

public import ShiftedEvenBeta.DilationPoles
public import ShiftedEvenBeta.RowIntegrality

@[expose] public section

namespace ShiftedEvenBeta

open PowerSeries Finset BetaCommon

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {B m S E J : ℕ}

theorem dilatedCoeff_scale (m p : ℕ) [Fact p.Prime] (hE : E ≤ S) (j : Fin S) (x : ℚ) :
    (p : ℚ)^(S-E+(m-1)) * x = (p : ℚ)^(order m j) * dilatedCoeff p E j.val x := by
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [order, dilatedCoeff, pow_add, pow_add, pow_sub₀ _ hn hE, pow_sub₀ _ hn j.isLt.le]
  field_simp

structure DilationData (p S E : ℕ) [Fact p.Prime] (c : Pole p → Fin S → ℚ)
    (d : Pole 1 → Fin S → ℚ) (u : ℚ) : Prop where
  unit : localNorm p u = 1
  bound : ∀ i j, localNorm p (dilatedCoeff p E j.val (c i j)) ≤ 1
  interior : ∀ i : Pole p, i.val ≠ 0 → i.val < p → ∀ j : Fin S,
    localNorm p (dilatedCoeff p E j.val (c i j)) < 1
  last : ∀ j : Fin S,
    localNorm p (dilatedCoeff p E j.val (c (Fin.last p) j) - u * d 1 j) < 1

theorem dilation_data (hB : 0 < B) (hm : Odd m) (hdeg : 5 * (m * oddTotientSum B) < S)
    (hp : 2 < p) (hpB : 2*(2*B-1) < p)
    (hmod : p ≡ 1 [MOD modulus B]) (z : Fin (J+1) → ℤ) (hE : 2*J < S)
    {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ}
    (hc : IsPoleExpansion B m S p ((homogeneousMultiplier J z p).map (Int.castRingHom ℚ)) c)
    (hd : IsPoleExpansion B m S 1 ((homogeneousMultiplier J z 1).map (Int.castRingHom ℚ)) d) :
    ∃ u : ℚ, DilationData p S (2*J) c d u := by
  obtain ⟨u, hu, hz⟩ := dilation_zero hdeg hp hpB hmod z hc hd
  have hmid := dilation_interior hp hdeg hE _ hc
  have href {n : ℕ} (hn : Odd n) {a : Pole n → Fin S → ℚ}
      (ha : IsPoleExpansion B m S n ((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)) a)
      (j : Fin S) : a (Fin.last n) j = -((-1 : ℚ)^(S-j.val) * a 0 j) := by
    have hw (t : ℚ) : ((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)).eval
        (-2*(n:ℚ)-t) = ((homogeneousMultiplier J z n).map (Int.castRingHom ℚ)).eval t := by
      rw [Polynomial.eval_map, Polynomial.eval_map, homogeneousMultiplier_reflect]
    simpa using poleExpansion_reflect hB hm hn hw ha 0 j
  have hl (j : Fin S) : localNorm p (dilatedCoeff p (2*J) j.val (c (Fin.last p) j) -
      u * d 1 j) < 1 := by
    have he : dilatedCoeff p (2*J) j.val (c (Fin.last p) j) - u * d 1 j =
        (-1 : ℚ)^(S-j.val+1) * (dilatedCoeff p (2*J) j.val (c 0 j) - u * d 0 j) := by
      rw [href ((Fact.out : p.Prime).odd_of_ne_two (by omega)) hc j,
        show (1 : Pole 1) = Fin.last 1 by decide, href odd_one hd j]
      rw [pow_succ]
      unfold dilatedCoeff
      ring
    rw [he, localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, one_mul]
    exact hz j
  refine ⟨u, hu, ?_, hmid, hl⟩
  intro i j
  have hd' (a : Pole 1) : localNorm p (u * d a j) ≤ 1 := by
    rw [localNorm_mul, hu, one_mul]
    exact localNorm_at_one hp hdeg _ hd a j
  by_cases h₀ : i.val = 0
  · rw [show i = 0 from Fin.ext h₀]
    exact localNorm_of_close (hz j) (hd' _)
  by_cases h₁ : i.val = p
  · rw [show i = Fin.last p from Fin.ext h₁]
    exact localNorm_of_close (hl j) (hd' _)
  exact (hmid i h₀ (by omega) j).le

namespace DilationData

variable {c : Pole p → Fin S → ℚ} {d : Pole 1 → Fin S → ℚ} {u : ℚ}

private theorem localNorm_grid_ratio {b k : ℕ} (hb : 2*b < p)
    (hk : k < p*b) : localNorm p ((p : ℚ) / (2*k+1)) ≤ 1 := by
  let m := 2*k+1
  have hm : 0 < m := by unfold m; omega
  have hmp : m < p*p := by
    have h := Nat.mul_lt_mul_of_pos_left hb (Fact.out : p.Prime).pos
    rw [Nat.mul_left_comm p 2] at h
    unfold m
    omega
  rw [show 2*(k : ℚ)+1 = (m : ℚ) by unfold m; push_cast; rfl]
  by_cases hd : p ∣ m
  · obtain ⟨a, ha⟩ := hd
    have ha' : a < p := Nat.lt_of_mul_lt_mul_left (ha ▸ hmp)
    have ha₀ : 0 < a := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at ha; omega
    rw [ha, Nat.cast_mul, div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) _, ← one_div, localNorm_div, localNorm_one, localNorm_small ha₀ ha', div_one]
  · rw [localNorm_div, localNorm_nat_unit hd, div_one]
    exact localNorm_nat _


theorem derived_data (h : DilationData p S E c d u) (m : ℕ) :
    DilationData p S E (derived m c) (derived m d) u := by
  let w (j : Fin S) : ℚ := (order m j - 1).choose (m-1)
  have hw (j : Fin S) : localNorm p (w j) ≤ 1 := localNorm_nat _
  have he (i : Pole p) (j : Fin S) : dilatedCoeff p E j.val (derived m c i j) =
      dilatedCoeff p E j.val (c i j) * w j := by
    dsimp only [derived, w, dilatedCoeff]
    ring
  refine ⟨h.unit, ?_, ?_, ?_⟩
  · intro i j
    rw [he, localNorm_mul]
    exact (mul_le_of_le_one_right (localNorm_nonneg _) (hw j)).trans (h.bound i j)
  · intro i hi hi' j
    rw [he]
    exact localNorm_mul_lt (h.interior i hi hi' j) (hw j)
  · intro j
    rw [he, show u * derived m d 1 j = u * d 1 j * w j by dsimp [derived, w]; ring, ← sub_mul]
    exact localNorm_mul_lt (h.last j) (hw j)

theorem rho_small (h : DilationData p S E c d u) (hE : E ≤ S) (hm : 0 < m) (s : ℕ) :
    localNorm p ((p : ℚ)^(S-E+(m-1)) * rho m c s) < 1 := by
  unfold rho
  split
  · next hs =>
      let j : Fin S := ⟨S+m-1-s, hs.1⟩
      rw [mul_sum]
      apply localNorm_sum_lt_one
      intro i _
      rw [mul_left_comm, dilatedCoeff_scale m p hE j, localNorm_mul, localNorm_pow,
        show localNorm p (-1) = 1 by simp [localNorm], one_pow, one_mul]
      apply localNorm_mul_lt _ ((h.derived_data m).bound i j)
      rw [localNorm_pow]
      exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self
        (hm.trans_le (order_bounds hm j).1).ne'
  · simp

private theorem grid_term_scale (hE : E ≤ S) (m : ℕ) (j : Fin S) (x : ℚ) (p : ℕ)
    [Fact p.Prime] (t : ℚ) (k : ℕ) :
    (p : ℚ)^(S-E+(m-1)) * x * ((-1 : ℚ)^k / t^(order m j)) =
      dilatedCoeff p E j.val x * ((-1 : ℚ)^k * ((p : ℚ)/t)^(order m j)) := by
  rw [dilatedCoeff_scale m p hE j, div_pow]
  ring

/-- The sole surviving index in the ith block is ip + (p−1)/2.
For p ≡ 1 modulo 4 its sign equals the seed sign. -/
private theorem dilation_grid_chunk {b i e : ℕ} {x y : ℚ} (hp : 2 < p) (hb : 2*b < p)
    (hi : i < b) (he : 0 < e) (hmod : p ≡ 1 [MOD 4])
    (hx : localNorm p x ≤ 1) (hxy : localNorm p (x-y) < 1) :
    localNorm p ((∑ j ∈ range p, x * ((-1 : ℚ)^(i*p+j) *
      ((p : ℚ)/(2*((i*p+j : ℕ) : ℚ)+1))^e)) - y * ((-1 : ℚ)^i / (2*(i:ℚ)+1)^e)) < 1 := by
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp hmod.symm
  let k := 2*v
  have hk : k < p := by unfold k; omega
  have hkw : 2 * (k : ℚ) + 1 = (p : ℚ) := by exact_mod_cast (show 2*k+1 = p by unfold k; omega)
  have hsplit (j : ℕ) : 2*((i*p+j : ℕ) : ℚ)+1 =
      2*((j:ℚ)-k)+(p:ℚ)*(2*(i:ℚ)+1) := by
    push_cast
    linear_combination hkw
  let f (j : ℕ) := x * ((-1 : ℚ)^(i*p+j) * ((p : ℚ)/(2*((i*p+j : ℕ) : ℚ)+1))^e)
  have hf : f k = x * ((-1 : ℚ)^i / (2*(i:ℚ)+1)^e) := by
    have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    unfold f
    rw [hsplit, sub_self, mul_zero, zero_add,
      div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) _,
      inv_pow, pow_add, (even_two_mul v).neg_one_pow, mul_one, Nat.mul_comm i p,
      pow_mul, ho.neg_one_pow, div_eq_mul_inv]
  change localNorm p ((∑ j ∈ range p, f j) - _) < 1
  rw [← add_sum_erase _ f (mem_range.mpr hk), add_comm, add_sub_assoc, hf, ← sub_mul]
  refine (localNorm_add _ _).trans_lt (max_lt (localNorm_sum_lt_one _ _ ?_)
    (localNorm_mul_lt hxy ?_))
  · intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    have hn : localNorm p (2*((i*p+j : ℕ) : ℚ)+1) = 1 := by
      rw [hsplit]
      apply localNorm_unit_add
      · rw [localNorm_mul, localNorm_two hp, localNorm_diff_unit hk (mem_range.mp hj) hne, one_mul]
      · apply localNorm_mul_lt localNorm_self
        exact_mod_cast localNorm_nat (p := p) (2*i+1)
    unfold f
    rw [mul_comm]
    apply localNorm_mul_lt _ hx
    rw [localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, one_mul, localNorm_pow, localNorm_div, hn, div_one]
    exact pow_lt_one₀ (localNorm_nonneg _) localNorm_self he.ne'
  · have hn : localNorm p (2*(i:ℚ)+1) = 1 := by
      exact_mod_cast localNorm_small (p := p) (n := 2*i+1) (by omega) (by omega)
    rw [localNorm_div, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, localNorm_pow, hn, one_pow, div_one]

def signedSum (t e : ℕ) : ℚ := ∑ k ∈ range t, (-1 : ℚ)^k / (2*(k:ℚ)+1)^e

theorem interior_sum (h : DilationData p S E c d u) (hE : E ≤ S) {b : ℕ} (hb : 2*b < p)
    (i : Fin p) (j : Fin S) :
    localNorm p ((p : ℚ)^(S-E+(m-1)) * c i.castSucc j *
      signedSum (i.val*b) (order m j)) < 1 := by
  by_cases h₀ : i.val = 0
  · simp [signedSum, h₀]
  rw [signedSum, mul_sum]
  apply localNorm_sum_lt_one
  intro k hk
  rw [grid_term_scale hE m j]
  apply localNorm_mul_lt (h.interior i.castSucc h₀ i.isLt j)
  rw [localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
    one_pow, one_mul, localNorm_pow]
  exact pow_le_one₀ (localNorm_nonneg _)
    (localNorm_grid_ratio hb ((mem_range.mp hk).trans_le (Nat.mul_le_mul_right b i.isLt.le)))

theorem last_sum (h : DilationData p S E c d u) (hE : E ≤ S) {b : ℕ} (hp : 2 < p)
    (hb : 2*b < p) (hmod : p ≡ 1 [MOD 4]) (j : Fin S) :
    localNorm p ((p : ℚ)^(S-E+(m-1)) * c (Fin.last p) j * signedSum (p*b) (order m j) -
      u * d 1 j * signedSum b (order m j)) < 1 := by
  rw [signedSum, signedSum, mul_sum, split_dilation_sum, mul_sum, ← sum_sub_distrib]
  apply localNorm_sum_lt_one
  intro i hi
  simp only [grid_term_scale hE m j]
  have ho : 0 < order m j := (Nat.sub_pos_of_lt j.isLt).trans_le (Nat.le_add_right _ _)
  exact dilation_grid_chunk hp hb (mem_range.mp hi) ho hmod (h.bound _ j) (h.last j)

theorem row (h : DilationData p S E c d u) (hE : E ≤ S) (m : ℕ) {b : ℕ} (hp : 2 < p)
    (hb : 2*b < p) (hmod : p ≡ 1 [MOD 4]) :
    localNorm p ((p : ℚ)^(S-E+(m-1)) * rowConstant m b c - u * rowConstant m b d) < 1 := by
  let F {n : ℕ} (a : Pole n → Fin S → ℚ) (i : Pole n) (j : Fin S) :=
    (-1 : ℚ)^i.val * derived m a i j * (b : ℚ)^order m j * signedSum (i.val*b) (order m j)
  have hr {n : ℕ} (a : Pole n → Fin S → ℚ) : rowConstant m b a = -∑ i, ∑ j, F a i j := rfl
  have hd : rowConstant m b d = -∑ j, F d 1 j := by
    rw [hr, Fin.sum_univ_two]
    have hzero (j : Fin S) : F d 0 j = 0 := by simp [F, signedSum]
    simp only [hzero, sum_const_zero, zero_add]
  have hw (i : ℕ) (j : Fin S) : localNorm p ((-1 : ℚ)^i * (b : ℚ)^order m j) ≤ 1 := by
    rw [localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, one_mul, localNorm_pow]
    exact pow_le_one₀ (localNorm_nonneg _) (localNorm_nat _)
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
    have hh := (h.derived_data m).interior_sum (m := m) hE hb i j
    convert localNorm_mul_lt hh (hw i.val j) using 2
    simp only [F, Fin.val_castSucc]
    ring
  · rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply localNorm_sum_lt_one
    intro j _
    have hh := (h.derived_data m).last_sum (m := m) hE hp hb hmod j
    convert localNorm_mul_lt hh (hw 1 j) using 2
    have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    simp only [F, Fin.val_last, Fin.val_one, one_mul, ho.neg_one_pow, pow_one]
    ring

end DilationData

end

end ShiftedEvenBeta
