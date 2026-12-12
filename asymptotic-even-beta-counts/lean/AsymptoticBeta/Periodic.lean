module

public import AsymptoticBeta.Residue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
namespace AsymptoticBeta
open Polynomial Filter
open scoped Topology
variable {ι : Type*} {w x : ι → ℝ} {Q A B : ℝ[X]} {N : ℕ} {R : ℝ → ℝ}

/-- R is a nonzero rational kernel satisfying the same first-order
recurrence as the weights. Only its values off a finite set are used here. -/
def Companion (A B : ℝ[X]) (R : ℝ → ℝ) : Prop :=
  ∀ᶠ z in cofinite, A.eval z ≠ 0 ∧ R z ≠ 0 ∧
    A.eval z * R (z+1) = B.eval z * R z

theorem right_cofinite (a : ℝ) :
    Tendsto (fun u : ℝ ↦ a + u) (𝓝[>] 0) cofinite := by
  have ht : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun u : ℝ ↦ a + u) (𝓝[>] 0) (𝓝 a) := by simpa using ht.const_add a
  apply Tendsto.mono_right _ (nhdsNE_le_cofinite a)
  refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u h
  exact ne_of_gt (lt_add_of_pos_right a h)

def quotient (w x : ι → ℝ) (Q : ℝ[X]) (R : ℝ → ℝ) (z : ℝ) : ℝ :=
  Cauchy w x Q z / (R z * Q.eval z)

theorem Shift.periodic (S : Shift w x A B) (hr : Companion A B R) (hx : Separated x)
    (ho : Orthogonal w x Q N) (hQ : Q ≠ 0) (hN : 0 < N)
    (ha : A.natDegree + Q.natDegree ≤ N) (hb : B.natDegree + Q.natDegree ≤ N) (i : ι) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      quotient w x Q R (x (S.step i) + u) = quotient w x Q R (x i + u) := by
  have hs := ho.mass_sum hN
  have hq := eventually_eval_ne_zero_cofinite hQ
  filter_upwards [off_grid hx hs i, off_grid hx hs (S.step i),
    (right_cofinite (x i)).eventually hr,(right_cofinite (x (S.step i))).eventually hr,
    (right_cofinite (x i)).eventually hq,(right_cofinite (x (S.step i))).eventually hq]
    with u hi hj he he' hp hp'
  have hz : x (S.step i) + u = x i + u + 1 := by rw [S.point];ring
  rw [hz] at hj he' hp' ⊢
  have ht := S.equation ho hN ha hb hi.1 hi.2 hj.2
  unfold quotient
  apply (div_eq_div_iff (mul_ne_zero he'.2.1 hp') (mul_ne_zero he.2.1 hp)).mpr
  apply mul_left_cancel₀ he.1
  calc
    _ = (A.eval (x i + u) * Q.eval (x i + u) * Cauchy w x Q (x i + u + 1)) * R (x i + u) := by ring
    _ = (B.eval (x i + u) * R (x i + u)) * (Q.eval (x i + u + 1) * Cauchy w x Q (x i + u)) := by
      rw [ht]; ring
    _ = _ := by rw [← he.2.2]; ring

theorem quotient_limit (hx : Separated x) (ho : Orthogonal w x Q N) (hN : 0 < N)
    {j : ι} (hc : ContinuousAt R (x j)) (hr : R (x j) ≠ 0) (hq : Q.eval (x j) ≠ 0) :
    Tendsto (fun u ↦ u * quotient w x Q R (x j + u)) (𝓝[>] 0) (𝓝 (w j / R (x j))) := by
  have ht : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun u : ℝ ↦ x j + u) (𝓝[>] 0) (𝓝 (x j)) := by
    simpa using ht.const_add (x j)
  have hd := (hc.tendsto.comp hu).mul (Q.continuous.continuousAt.tendsto.comp hu)
  have hlim := (cauchy_residue hx (ho.mass_sum hN) j).div hd (mul_ne_zero hr hq)
  rw [mul_div_mul_right _ _ hq] at hlim
  exact hlim.congr fun u ↦ mul_div_assoc _ _ _

end AsymptoticBeta
