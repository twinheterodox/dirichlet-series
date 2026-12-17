module

public import BetaRecovery.Shifts

@[expose] public section
noncomputable section
namespace BetaRecovery

open Filter Topology Finset Polynomial

theorem layer_sum (t : Table) (i h M : ℕ) :
    partialSum (layer t i) h M =
      ∑ a ∈ range t.width, (weight t i a : ℝ) * sample (i+2*h) a M := by
  have e (m : ℕ) : iteratedDeriv (2*h) (layer t i) m =
      ∑ a ∈ range t.width, (weight t i a : ℝ) * pole (i+2*h) a m := by
    unfold layer
    rw [iteratedDeriv_fun_sum (fun a _ =>
      contDiffAt_const.mul (pole_smooth i a (2*h) (Nat.cast_nonneg m)))]
    simp only [iteratedDeriv_const_mul_field, even_shift]
  unfold partialSum sample
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem layer_limit (t : Table) (i h : ℕ) : ∃ r : ℚ,
    Tendsto (fun M => partialSum (layer t i) h M -
      (signed t i : ℝ) * sample (i+2*h) 0 M) atTop (𝓝 (r:ℝ)) := by
  choose r hr using shift_limit (i+2*h)
  refine ⟨∑ a ∈ range t.width, weight t i a * r a, ?_⟩
  have hs := tendsto_finsetSum (range t.width) fun a _ =>
    (hr a).const_mul (weight t i a : ℝ)
  simp only [layer_sum, signed, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Finset.sum_mul, ← sum_sub_distrib]
  simpa only [mul_sub, mul_assoc] using hs

def rowTerm (t : Table) (j h M : ℕ) :=
  partialSum (layer t (2*j)) h M + partialSum (layer t (2*j+1)) h M

theorem rowTerm_limit (t : Table) {P : ℚ[X]} (hp : presents t P) (j h : ℕ)
    (hj : j < t.depth) :
    ∃ r : ℚ, Tendsto (rowTerm t j h) atTop (𝓝 ((r:ℝ) + P.coeff j * V (h+j))) := by
  obtain ⟨r,hr⟩ := layer_limit t (2*j) h
  obtain ⟨s,hs⟩ := layer_limit t (2*j+1) h
  obtain ⟨hz,he⟩ := hp.2 j hj
  rw [hz] at hr
  simp only [Rat.cast_zero, zero_mul, sub_zero] at hr
  rw [he, show 2*j+1+2*h = 2*(h+j)+1 by omega] at hs
  have hv := hs.add ((base_limit (h+j)).const_mul (P.coeff j : ℝ))
  refine ⟨r+s, ?_⟩
  unfold rowTerm
  simpa only [sub_add_cancel, Rat.cast_add, add_assoc] using hr.add hv

end BetaRecovery
