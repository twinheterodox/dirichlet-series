module

public import UniformBeta.Reduction

@[expose] public section
namespace UniformBeta
open FifteenBeta.IntervalSeed BetaCommon PoweredBeta PowerSeries Finset
noncomputable section

def Rel (A : PowerSeries ℚ) (a : PowerSeries F) :=
  ∀ n, Red (coeff n A) (coeff n a)

namespace Rel
variable {A B : PowerSeries ℚ} {a b : PowerSeries F}

theorem mul (h : Rel A a) (k : Rel B b) : Rel (A*B) (a*b) := by
  intro n
  rw [coeff_mul,coeff_mul]
  exact Red.sum _ fun i _ ↦ (h _).mul (k _)

theorem add (h : Rel A a) (k : Rel B b) : Rel (A+B) (a+b) := by
  intro n
  rw [map_add,map_add]
  exact (h _).add (k _)

theorem const {x : ℚ} {z : F} (h : Red x z) : Rel (C x) (C z) := by
  intro n
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact Red.zero

theorem one : Rel 1 1 := by simpa only [map_one] using const Red.one

theorem indet : Rel X X := by
  intro n
  rw [coeff_X,coeff_X]
  split
  · exact Red.one
  · exact Red.zero

theorem pow (h : Rel A a) (n : ℕ) : Rel (A^n) (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem unit {u : ℤ} (h : UnitReduction P A) (h₀ : Near (coeff 0 A) u) :
    Rel A (C (u:F)) := by
  intro n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst n
    simp only [ite_true]
    exact ⟨u,rfl,h₀⟩
  · simp [hn]
    apply Red.ofNear _ Red.zero
    rw [Near,sub_zero]
    exact h.small n (Nat.pos_of_ne_zero hn)

theorem cancel (h : Rel (A*B) (a*b)) (k : Rel B b) (hu : localNorm P (coeff 0 B) = 1) :
    Rel A a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply Red.cancel _ (k 0) hu
    have hm : (n,0) ∈ antidiagonal n := mem_antidiagonal.mpr rfl
    have hr : Red (∑ i ∈ (antidiagonal n).erase (n,0), coeff i.1 A * coeff i.2 B)
        (∑ i ∈ (antidiagonal n).erase (n,0), coeff i.1 a * coeff i.2 b) := by
      apply Red.sum
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      rw [mem_antidiagonal] at hi
      have hj : i.1 < n := by
        by_contra! hf
        exact hne (Prod.ext (by omega) (by omega))
      exact (ih _ hj).mul (k _)
    rw [sum_erase_eq_sub hm,sum_erase_eq_sub hm] at hr
    have hh := (h n).sub hr
    rw [coeff_mul,coeff_mul,sub_sub_cancel,sub_sub_cancel] at hh
    exact hh

end Rel

def product : List ℤ → PowerSeries F
  | [] => 1
  | z :: l => (C (z:F) + X) * product l

theorem roots_red (l : List ℤ) : Rel (roots l) (product l) := by
  induction l with
  | nil => exact Rel.one
  | cons z l ih =>
    rw [roots,product,lin, Nat.cast_one,map_one,one_mul]
    exact ((Rel.const (Red.ofInt _)).add Rel.indet).mul ih

theorem product_append (l k : List ℤ) : product (l++k) = product l * product k := by
  induction l with
  | nil => simp [product]
  | cons z l ih => rw [List.cons_append,product,product,ih,mul_assoc]

theorem product_pow (a : Code) (n : ℕ) : product (a.pow n).roots = product a.roots ^ n := by
  induction n with
  | zero => simp [Code.pow,Code.one,product]
  | succ n ih => simp only [Code.pow,Code.mul,product_append,ih,pow_succ]; ring

end
end UniformBeta
