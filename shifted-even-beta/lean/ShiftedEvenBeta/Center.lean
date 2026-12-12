module

public import ShiftedEvenBeta.Assembly
public import BetaCommon.MidpointIntegral

@[expose] public section

namespace ShiftedEvenBeta

open Polynomial Finset BetaCommon
noncomputable section

def mirror : ℚ[X] →+* ℚ[X] := (C (-2 : ℚ) - X).compRingHom

theorem mirror_C (x : ℚ) : mirror (C x) = C x := C_comp

theorem eval_mirror (p : ℚ[X]) (x : ℚ) :
    (mirror p).eval x = p.eval (-2-x) := by
  change (p.comp _).eval x = _
  rw [eval_comp, eval_sub, eval_C, eval_X]

theorem mirror_factor (x : ℚ) : mirror (X + C x) = -(X + C (2-x)) := by
  rw [map_add, mirror_C, show mirror X = C (-2 : ℚ) - X from X_comp, map_sub, map_neg]
  abel

/-- The central block contains each distinct grid point exactly once. -/
def central (B : ℕ) : ℚ[X] :=
  ∏ d ∈ denominators B, ∏ v ∈ classes d, (X + C ((v : ℚ)/d))

def outer (B : ℕ) : ℚ[X] :=
  ∏ d ∈ denominators B, ∏ v ∈ classes d, ∏ j ∈ (range 5).erase 2,
    (X + C (2 * (j : ℚ) + (v : ℚ) / d - 4))

theorem central_monic (B : ℕ) : (central B).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem central_degree (B : ℕ) : (central B).natDegree = oddTotientSum B := by
  unfold central
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  apply sum_congr (s₂ := denominators B) rfl
  intro d hd
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp [classes_card (mem_denominators.mp hd).1]

theorem split_numerator (B : ℕ) : numerator B 1 = central B * outer B := by
  simp only [numerator, central, outer, mul_one, Nat.cast_one, ← prod_mul_distrib]
  refine prod_congr rfl fun d _ ↦ prod_congr rfl fun v _ ↦ ?_
  rw [← mul_prod_erase _ _ (show 2 ∈ range 5 by decide)]
  norm_num

theorem outer_degree (B : ℕ) : (outer B).natDegree ≤ oddTotientSum B * 5 := by
  have h := numerator_natDegree B 1
  have hn := (numerator_monic B 1).ne_zero
  rw [split_numerator] at h hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), mul_one] at h
  omega

theorem mirror_central {B : ℕ} (hB : 0 < B) : mirror (central B) = -central B := by
  have he (d : ℕ) (hd : d ∈ denominators B) :
      (∏ v ∈ classes d, mirror (X + C ((v : ℚ)/d))) =
        (-1 : ℚ[X])^d.totient * ∏ v ∈ classes d, (X + C ((v : ℚ)/d)) := by
    have ho := (mem_denominators.mp hd).1
    have hd₀ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
    calc
      _ = ∏ v ∈ classes d, -(X + C (((2*d-v : ℕ) : ℚ)/d)) := by
        refine prod_congr rfl fun v hv ↦ ?_
        rw [mirror_factor, Nat.cast_sub (mem_classes.mp hv).1.le]
        push_cast
        rw [sub_div, mul_div_cancel_right₀ _ hd₀]
      _ = _ := by rw [prod_neg, classes_card ho, prod_classes_reflect d (fun v ↦ X + C ((v : ℚ)/d))]
  simp only [central, map_prod]
  rw [prod_congr rfl he, prod_mul_distrib, prod_pow_eq_pow_sum,
    show (∑ d ∈ denominators B, d.totient) = oddTotientSum B from rfl,
    (totientSum_odd hB).neg_one_pow, neg_one_mul]

theorem mirror_outer {B : ℕ} (hB : 0 < B) : mirror (outer B) = outer B := by
  have h : mirror (numerator B 1) = -numerator B 1 := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change (mirror (numerator B 1)).eval t = (-numerator B 1).eval t
    rw [eval_mirror, eval_neg]
    simpa using numerator_reflect hB odd_one t
  rw [split_numerator, map_mul, mirror_central hB, neg_mul, neg_inj] at h
  exact mul_left_cancel₀ (central_monic B).ne_zero h

def omitRoot (B : ℕ) (x : ℚ) : ℚ[X] := central B /ₘ (X + C x)

variable {B b m l : ℕ}

theorem split_central (hb : Odd b) (hle : b ≤ 2*B-1) (hl : l < b) :
    central B = (X + C (gridPoint b l)) * omitRoot B (gridPoint b l) := by
  obtain ⟨d, hd, v, hv, k, hk, he⟩ := reduce_grid (l := 1) hb hle
    (show Odd (2*l+1) from ⟨_, rfl⟩) (by omega)
  have hk0 : k = 0 := by have := mem_range.mp hk; omega
  have hgrid : gridPoint b l = (v : ℚ)/d := by simpa [hk0, gridPoint] using he
  have hdiv : X + C (gridPoint b l) ∣ central B := by
    rw [hgrid]
    exact dvd_trans (dvd_prod_of_mem (fun u : ℕ ↦ X + C ((u : ℚ)/d)) hv)
      (dvd_prod_of_mem (fun d ↦ ∏ v ∈ classes d, (X + C ((v : ℚ)/d))) hd)
  obtain ⟨p, hp⟩ := hdiv
  rw [omitRoot, hp, mul_divByMonic_cancel_left _ (monic_X_add_C _)]

def kernelPoly (B m b : ℕ) : ℚ[X] :=
  ∑ l ∈ range b, C ((-1 : ℚ)^l) * omitRoot B (gridPoint b l)^m

theorem kernel_degree (B m b : ℕ) : (kernelPoly B m b).natDegree ≤ weightDegree B m := by
  refine natDegree_sum_le_of_forall_le _ _ fun l _ ↦ (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, omitRoot, natDegree_divByMonic _ (monic_X_add_C _),
    central_degree, natDegree_X_add_C, weightDegree]

theorem mirror_kernel (hb : Odd b) (hle : b ≤ 2*B-1) (m : ℕ) :
    mirror (kernelPoly B m b) = kernelPoly B m b := by
  have hp := hb.pos
  unfold kernelPoly
  rw [map_sum, ← sum_range_reflect (fun l ↦ C ((-1 : ℚ)^l) * omitRoot B (gridPoint b l)^m)]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have hx : 2 - gridPoint b l = gridPoint b (b-1-l) := by
    unfold gridPoint
    rw [Nat.cast_sub (by omega : l ≤ b-1), Nat.cast_sub hp]
    push_cast
    field_simp
    ring
  have hh := congrArg mirror (split_central hb hle hl')
  rw [mirror_central (by omega), map_mul, mirror_factor, hx, neg_mul, neg_inj,
    split_central hb hle (by omega : b-1-l < b)] at hh
  have hs : (-1:ℚ)^(b-1-l) = (-1:ℚ)^l := by
    have he : Even (b-1-l+l) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hb; omega
    have h := he.neg_one_pow (α := ℚ)
    rw [pow_add] at h
    calc
      _ = (-1:ℚ)^(b-1-l) * ((-1:ℚ)^l * (-1:ℚ)^l) := by
        rw [← pow_add, (show Even (l+l) from ⟨l,rfl⟩).neg_one_pow, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  rw [map_mul, mirror_C, map_pow mirror, hs, mul_left_cancel₀ (monic_X_add_C _).ne_zero hh]

end
end ShiftedEvenBeta
