module

public import AsymptoticBeta.Periodic

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Filter
open scoped Topology
variable {ι : Type*} {w x : ι → ℝ} {Q A B : ℝ[X]} {M N : ℕ} {R : ℝ → ℝ}

/-- We use two sequences of points in the same orbit. Their normalized
masses differ, even after excluding any finite set of exceptional points. -/
def Shift.Mismatch (S : Shift w x A B) (R : ℝ → ℝ) : Prop :=
  ∀ U ∈ (cofinite : Filter ℝ), ∃ (i : ι) (n : ℕ),
    let j := S.step^[n] i
    x i ∈ U ∧ x j ∈ U ∧ w i / R (x i) ≠ w j / R (x j)

theorem Shift.iterate (S : Shift w x A B) (hr : Companion A B R) (hx : Separated x)
    (ho : Orthogonal w x Q N) (hQ : Q ≠ 0) (hN : 0 < N)
    (ha : A.natDegree + Q.natDegree ≤ N) (hb : B.natDegree + Q.natDegree ≤ N)
    (i : ι) (n : ℕ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      quotient w x Q R (x (S.step^[n] i) + u) = quotient w x Q R (x i + u) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [S.periodic hr hx ho hQ hN ha hb (S.step^[n] i),ih] with u h₁ h₂
    exact h₁.trans h₂

theorem Shift.full (S : Shift w x A B) (hr : Companion A B R) (hx : Separated x)
    (hc : ∀ᶠ z in cofinite, ContinuousAt R z) (hd : S.Mismatch R)
    (hm : 0 < M) (hmn : M ≤ N) (ha : A.natDegree + M ≤ N + 1)
    (hb : B.natDegree + M ≤ N + 1) (hs : Moments w x (N+M)) :
    Full (moment w x) M N := by
  by_contra hf
  obtain ⟨Q,hQ,hM,ho⟩ := orthogonal_of_not_full hm hs hf
  have hU : ∀ᶠ z in cofinite, ContinuousAt R z ∧ R z ≠ 0 ∧ Q.eval z ≠ 0 :=
    hc.and ((hr.mono fun _ h ↦ h.2.1).and (eventually_eval_ne_zero_cofinite hQ))
  obtain ⟨i,n,hi,hj,hne⟩ := hd _ hU
  let j := S.step^[n] i
  have hN := hm.trans_le hmn
  have h₁ := quotient_limit hx ho hN hi.1 hi.2.1 hi.2.2
  have h₂ := quotient_limit hx ho hN hj.1 hj.2.1 hj.2.2
  have he := S.iterate hr hx ho hQ hN (by omega) (by omega) i n
  apply hne
  exact tendsto_nhds_unique h₁ (h₂.congr' (he.mono fun u hu ↦ congrArg (u * ·) hu))

/-- Rectangular rank and the principal-minor consequence for a signed
measure on a discrete set. Only real evaluations of the kernel are needed. -/
theorem Shift.nonzero (S : Shift w x A B) (hr : Companion A B R) (hx : Separated x)
    (hc : ∀ᶠ z in cofinite, ContinuousAt R z) (hd : S.Mismatch R)
    (hm : 0 < M) (hmn : M ≤ N) (ha : A.natDegree + M ≤ N + 1)
    (hb : B.natDegree + M ≤ N + 1) (hs : Moments w x (N+M)) :
    ∃ m ∈ Finset.Icc M N, (hankel (moment w x) m).det ≠ 0 :=
  principal_minor hmn (S.full hr hx hc hd hm hmn ha hb hs)

end AsymptoticBeta
