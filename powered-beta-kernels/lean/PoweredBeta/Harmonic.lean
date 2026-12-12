module

public import BetaCommon.DilationSeries
public import PoweredBeta.LinearForms

@[expose] public section

namespace PoweredBeta
open Finset BetaCommon

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem localNorm_two (hp : 2 < p) : localNorm p 2 = 1 := by
  exact_mod_cast localNorm_small (p := p) (n := 2) (by decide) hp

theorem localNorm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, localNorm p (f i) ≤ 1) : localNorm p (∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (localNorm_add _ _).trans (max_le (h i (mem_insert_self i s))
      (ih fun j hj ↦ h j (mem_insert_of_mem hj)))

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


theorem harmonic_congruence {b e : ℕ} (hp : 2 < p) (hb : 2*b < p)
    (he : 0 < e) (hmod : p ≡ 1 [MOD 4]) :
    localNorm p ((p:ℚ)^e * signedSum (p*b) e - signedSum b e) < 1 := by
  rw [signedSum, signedSum, mul_sum, split_dilation_sum, ← sum_sub_distrib]
  apply localNorm_sum_lt_one
  intro i hi
  have hh := dilation_grid_chunk (x := 1) (y := 1) hp hb (mem_range.mp hi) he hmod
    (by simp) (by simp)
  simp only [one_mul, div_pow] at hh
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh

theorem harmonic_bound {N i e : ℕ} (hp : 2*N < p) (hi : i ≤ N*p) :
    localNorm p ((p:ℚ)^e * signedSum i e) ≤ 1 := by
  rw [signedSum, mul_sum]
  apply localNorm_sum_le_one
  intro k hk
  have hb := localNorm_grid_ratio hp ((mem_range.mp hk).trans_le (hi.trans_eq (mul_comm N p)))
  rw [show (p:ℚ)^e * ((-1:ℚ)^k / (2*(k:ℚ)+1)^e) =
    (-1:ℚ)^k * ((p:ℚ)/(2*k+1))^e by rw [div_pow]; ring,
      localNorm_mul, localNorm_pow, show localNorm p (-1) = 1 by simp [localNorm],
      one_pow, one_mul, localNorm_pow]
  exact pow_le_one₀ (localNorm_nonneg _) hb

end
end PoweredBeta
