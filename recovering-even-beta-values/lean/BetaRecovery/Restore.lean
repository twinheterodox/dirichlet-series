module

public import BetaRecovery.Orders

@[expose] public section
noncomputable section
namespace BetaRecovery

open Finset Polynomial

theorem recover_constant (K : Submodule ℚ ℝ) (h1 : 1 ∈ K)
    (t : Table) (P : ℚ[X]) (hp : presents t P) (hd : P.natDegree ≤ 51)
    (h0 : P.coeff 0 ≠ 0) (hj : J t 0 ∈ K)
    (hb : ∀ j : ℕ, j < 51 → beta (2*(j+1)+2) ∈ K) : beta 2 ∈ K := by
  obtain ⟨r,hr⟩ := rational_error t P hp 0
  have mem : row P 0 ∈ K := by
    rw [hr] at hj
    exact (K.add_mem_iff_right (rational_member h1 r)).mp hj
  unfold row at mem
  rw [sum_range_succ'] at mem
  simp only [Nat.zero_add] at mem
  have tail : ∑ j ∈ range P.natDegree, (P.coeff (j+1) : ℝ) * V (j+1) ∈ K := by
    apply K.sum_mem
    intro j hj
    exact scale_member _ (scale_member _ (hb j (lt_of_lt_of_le (mem_range.mp hj) hd)))
  have val := (K.add_mem_iff_right tail).mp mem
  exact unscale_member (scale 0) (by unfold scale; positivity)
    (unscale_member _ h0 val)

/-- General calculation behind Corollary 4. Either undifferentiated sum
restores the missing first value from the finite 51 observations. -/
theorem restore (t u : Table) (P Q : ℚ[X]) (hp : presents t P) (hq : presents u Q)
    (hd : P.natDegree = 16) (he : Q.natDegree = 34) (hc : IsCoprime P Q)
    (p0 : P.coeff 0 ≠ 0)
    (K : Submodule ℚ ℝ) (h1 : 1 ∈ K) (hy : ∀ i, observations t u 16 35 1 1 i ∈ K)
    (hz : J t 0 ∈ K ∨ (Q.coeff 0 ≠ 0 ∧ J u 0 ∈ K)) : beta 2 ∈ K := by
  have hb (j : ℕ) (hj : j < 51) : beta (2*(j+1)+2) ∈ K := by
    have e := window_member h1 (original_orders t u P Q hp hq hd he hc p0) hy ⟨j,hj⟩
    simpa only [Nat.add_comm 1 j] using e
  rcases hz with hz | ⟨q0,hz⟩
  · exact recover_constant K h1 t P hp (by omega) p0 hz hb
  · exact recover_constant K h1 u Q hq (by omega) q0 hz hb

end BetaRecovery
