module

public import PoweredBeta.Progression

@[expose] public section

namespace PoweredBeta

open Finset PowerSeries BetaCommon
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

/-- The same scalar works for every pole, even though the exact factors
in the local power series depend on the pole. -/
def Tracks (p : ℕ) [Fact p.Prime] (k : ℕ) (A B : ι → PowerSeries ℚ) : Prop :=
  ∃ u : ℚ, localNorm p u = 1 ∧ ∀ i, ∃ U : PowerSeries ℚ, UnitReduction p U ∧
    localNorm p (coeff 0 U - u) < 1 ∧ A i = C ((p:ℚ)^k) * B i * U

theorem close_product {a b x y : ℚ} (ha : localNorm p a ≤ 1) (hy : localNorm p y ≤ 1)
    (hx : localNorm p (a-x) < 1) (hb : localNorm p (b-y) < 1) :
    localNorm p (a*b - x*y) < 1 := by
  rw [show a*b - x*y = (b-y)*a + (a-x)*y by ring]
  exact (localNorm_add _ _).trans_lt (max_lt (localNorm_mul_lt hb ha) (localNorm_mul_lt hx hy))

namespace Tracks
variable {k l : ℕ} {A B D E : ι → PowerSeries ℚ}

theorem exact_scale (he : ∀ i, A i = C ((p:ℚ)^k) * B i) : Tracks p k A B :=
  ⟨1, localNorm_one, fun i ↦ ⟨1, UnitReduction.one, by simp, by rw [he, mul_one]⟩⟩

theorem mul (h : Tracks p k A B) (g : Tracks p l D E) :
    Tracks p (k+l) (fun i ↦ A i * D i) (fun i ↦ B i * E i) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,g⟩ := g
  refine ⟨x*y, by rw [localNorm_mul, hx, hy, one_mul], fun i ↦ ?_⟩
  obtain ⟨U,hU,hu,hA⟩ := h i
  obtain ⟨V,hV,hv,hD⟩ := g i
  refine ⟨U*V, hU.mul hV, ?_, by dsimp only; rw [hA,hD,pow_add,map_mul]; ring⟩
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply]
  exact close_product hU.unit.le hy.le hu hv

theorem prod {α : Type} (s : Finset α) (a b : α → ι → PowerSeries ℚ) (e : α → ℕ)
    (h : ∀ j ∈ s, Tracks p (e j) (a j) (b j)) :
    Tracks p (∑ j ∈ s, e j) (fun i ↦ ∏ j ∈ s, a j i) (fun i ↦ ∏ j ∈ s, b j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact exact_scale fun i ↦ by simp
  | @insert j t hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem pow (h : Tracks p k A B) (s : ℕ) :
    Tracks p (k*s) (fun i ↦ A i ^ s) (fun i ↦ B i ^ s) := by
  induction s with
  | zero => exact exact_scale fun i ↦ by simp
  | succ s ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.mul h

theorem unit_factor {a : ℤ} (ha : localNorm p (a:ℚ) = 1) (v : ι → ℤ) :
    Tracks p 0 (fun i ↦ lin p (a+p*v i)) (fun _ ↦ 1) := by
  refine ⟨a, ha, fun i ↦ ⟨lin p (a+p*v i), ?_, ?_, by simp⟩⟩
  · apply UnitReduction.linear _ localNorm_self
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    exact localNorm_unit_add ha (localNorm_mul_lt localNorm_self (localNorm_int _))
  · simp only [lin, coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_X,
      constantCoeff_C, mul_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_sub_cancel_left]
    exact localNorm_mul_lt localNorm_self (localNorm_int _)

omit [Fact p.Prime] in
theorem lin_scale (p : ℕ) (a : ℤ) : lin p (p*a) = C (p:ℚ) * lin 1 a := by
  simp only [lin, Int.cast_mul, Int.cast_natCast, map_mul, Nat.cast_one, map_one]
  ring

/-- One zero class in each run of p factors. The remaining factors are
independent of the pole modulo p. -/
theorem chunk (v : ι → ℤ) {s : ℤ} (hs : localNorm p (s:ℚ) = 1)
    {m : ℕ} (hm : m < p) :
    Tracks p 1
      (fun i ↦ ∏ j ∈ range p, lin p (s*(j-(m:ℤ))+p*v i))
      (fun i ↦ lin 1 (v i)) := by
  let a (j : ℕ) (i : ι) := lin p (s*(j-(m:ℤ))+p*v i)
  have h : Tracks p 0 (fun i ↦ ∏ j ∈ (range p).erase m, a j i) (fun _ ↦ 1) := by
    have he (j : ℕ) (hj : j ∈ (range p).erase m) : Tracks p 0 (a j) (fun _ ↦ 1) := by
      apply unit_factor
      rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, localNorm_mul,
        hs, one_mul]
      exact localNorm_diff_unit hm (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1
    simpa using prod ((range p).erase m) a (fun _ _ ↦ 1) (fun _ ↦ 0) he
  have hw : Tracks p 1 (a m) (fun i ↦ lin 1 (v i)) := by
    apply exact_scale
    intro i
    simp only [a, sub_self, mul_zero, zero_add, lin_scale, pow_one]
  have h' := hw.mul h
  have hi (i : ι) : a m i * ∏ j ∈ (range p).erase m, a j i = ∏ j ∈ range p, a j i :=
    mul_prod_erase _ (fun j ↦ a j i) (mem_range.mpr hm)
  simpa only [add_zero, mul_one, hi] using h'

end Tracks
end
end PoweredBeta
