module

public import BetaRecovery.Layers

@[expose] public section
noncomputable section
namespace BetaRecovery

open Filter Topology Finset Polynomial

theorem combine (t : Table) (h M : ℕ) :
    partialSum (fractions t) h M = ∑ j ∈ range t.depth, rowTerm t j h M := by
  have step (m : ℕ) : iteratedDeriv (2*h) (fractions t) m =
      ∑ j ∈ range t.depth, (iteratedDeriv (2*h) (layer t (2*j)) m +
        iteratedDeriv (2*h) (layer t (2*j+1)) m) := by
    have smooth (i : ℕ) := layer_smooth t i (2*h) (Nat.cast_nonneg (α := ℝ) m)
    unfold fractions
    rw [iteratedDeriv_fun_sum (fun j _ => (smooth (2*j)).add (smooth (2*j+1)))]
    exact sum_congr rfl fun j _ => iteratedDeriv_fun_add (smooth (2*j)) (smooth (2*j+1))
  unfold rowTerm partialSum
  simp_rw [step, Finset.mul_sum, mul_add]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_add_distrib

/-- Lemma 2, the alternating derivative sum formula in natural order. -/
theorem evaluation (t : Table) (P : ℚ[X]) (hp : presents t P) (h : ℕ) :
    ∃ r : ℚ, Tendsto (partialSum (fractions t) h) atTop (𝓝 ((r:ℝ) + row P h)) := by
  choose! r hr using fun j hj => rowTerm_limit t hp j h hj
  refine ⟨∑ j ∈ range t.depth, r j, ?_⟩
  have lim := tendsto_finsetSum (range t.depth) fun j hj => hr j (mem_range.mp hj)
  have eq : row P h = ∑ j ∈ range t.depth, (P.coeff j : ℝ) * V (h+j) := by
    apply sum_subset (range_mono hp.1)
    intro j _ hj
    have hd : P.natDegree < j := by simp only [mem_range] at hj; omega
    rw [coeff_eq_zero_of_natDegree_lt hd, Rat.cast_zero, zero_mul]
  have funEq : partialSum (fractions t) h = fun M => ∑ j ∈ range t.depth, rowTerm t j h M :=
    funext (combine t h)
  rw [eq, Rat.cast_sum, funEq]
  simpa only [sum_add_distrib] using lim

theorem rational_error (t : Table) (P : ℚ[X]) (hp : presents t P) (h : ℕ) :
    ∃ r : ℚ, J t h = (r:ℝ) + row P h := by
  obtain ⟨r,hr⟩ := evaluation t P hp h
  exact ⟨r, hr.limUnder_eq⟩

end BetaRecovery
