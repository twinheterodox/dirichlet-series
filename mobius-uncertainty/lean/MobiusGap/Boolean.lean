module
public import Mathlib
@[expose] public section

/-! The weighted subset inequality on the finite cubes that exhaust the
squarefree series. The two functions may have arbitrary complex values. -/
noncomputable section
open Finset
namespace MobiusGap

variable {P : Finset ℕ} {w : ℕ → ℝ} {u v : Finset ℕ → ℂ}

def SubsetPair (P : Finset ℕ) (u v : Finset ℕ → ℂ) : Prop :=
  ∀ S ⊆ P, v S = ∑ T ∈ S.powerset, u T

def mass (w : ℕ → ℝ) (P : Finset ℕ) (u : Finset ℕ → ℂ) : ℝ :=
  ∑ S ∈ P.powerset, if u S = 0 then 0 else ∏ p ∈ S, w p

theorem mass_nn (hw : ∀ p, 0 ≤ w p) (P : Finset ℕ) (u : Finset ℕ → ℂ) :
    0 ≤ mass w P u := by
  apply sum_nonneg
  intro S _
  split
  · exact le_rfl
  · exact prod_nonneg fun p _ => hw p

theorem mass_combine (hw : ∀ p, 0 ≤ w p) (P : Finset ℕ)
    (u v : Finset ℕ → ℂ) (g : ℂ → ℂ → ℂ) (hg : g 0 0 = 0) :
    mass w P (fun S => g (u S) (v S)) ≤ mass w P u + mass w P v := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have h : 0 ≤ ∏ p ∈ S, w p := prod_nonneg fun p _ => hw p
  by_cases hu : u S = 0 <;> by_cases hv : v S = 0 <;>
    simp [hu,hv,hg] <;> split <;> linarith

theorem mass_insert {p : ℕ} (hp : p ∉ P) (u : Finset ℕ → ℂ) :
    mass w (insert p P) u = mass w P u + w p * mass w P (fun S => u (insert p S)) := by
  unfold mass
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hs
  rw [prod_insert (notMem_mono (mem_powerset.mp hs) hp),mul_ite,mul_zero]

theorem cube_bound (hw : ∀ p, 0 ≤ w p) (h : SubsetPair P u v) (hu : u ∅ ≠ 0) :
    ∏ p ∈ P, (1 + w p) ≤ mass w P u * mass w P v := by
  induction P using Finset.induction_on generalizing u v with
  | empty =>
    have hv : v ∅ = u ∅ := by simpa using h ∅ (by simp)
    simp [mass,hv,hu]
  | @insert p P hp ih =>
    let x := fun S => u (insert p S)
    let y := fun S => v (insert p S)
    have h₀ : SubsetPair P u v := fun S hS => h S (hS.trans (subset_insert _ _))
    have h₁ (S : Finset ℕ) (hS : S ⊆ P) :
        y S = (∑ T ∈ S.powerset, u T) + ∑ T ∈ S.powerset, x T := by
      exact (h _ (insert_subset_insert p hS)).trans (sum_powerset_insert (notMem_mono hS hp) u)
    have base := ih h₀ hu
    have a := mass_nn hw P u
    have b := mass_nn hw P v
    have c := mass_nn hw P x
    have d := mass_nn hw P y
    have cross : ∏ q ∈ P, (1 + w q) ≤
        mass w P x * mass w P v + mass w P u * mass w P y := by
      by_cases hx : x ∅ = 0
      · rcases le_total (mass w P v) (mass w P y) with hv|hv
        · exact base.trans ((mul_le_mul_of_nonneg_left hv a).trans
            (le_add_of_nonneg_left (mul_nonneg c b)))
        have hz : SubsetPair P (fun S => u S + x S) y := by
          intro S hS
          rw [sum_add_distrib,h₁ S hS]
        have hh := ih hz (by simpa [hx] using hu)
        refine hh.trans ((mul_le_mul_of_nonneg_right
          (mass_combine hw P u x (· + ·) (by simp)) d).trans ?_)
        linarith [mul_le_mul_of_nonneg_left hv c]
      · rcases le_total (mass w P u) (mass w P x) with hv|hv
        · exact base.trans ((mul_le_mul_of_nonneg_right hv b).trans
            (le_add_of_nonneg_right (mul_nonneg a d)))
        have hz : SubsetPair P x (fun S => y S - v S) := by
          intro S hS
          change y S - v S = _
          rw [h₁ S hS,h₀ S hS,add_sub_cancel_left]
        refine (ih hz hx).trans ((mul_le_mul_of_nonneg_left
          (mass_combine hw P y v (· - ·) (by simp)) c).trans ?_)
        linarith [mul_le_mul_of_nonneg_right hv d]
    rw [prod_insert hp,mass_insert hp,mass_insert hp]
    change _ ≤ (mass w P u + w p * mass w P x) * (mass w P v + w p * mass w P y)
    linarith only [base,mul_le_mul_of_nonneg_left cross (hw p),
      mul_nonneg (sq_nonneg (w p)) (mul_nonneg c d)]

end MobiusGap
