module

public import BetaIntervals.SeedCode

@[expose] public section
namespace FifteenBeta.IntervalSeed
open PoweredBeta
open PowerSeries BetaCommon

def atI (l : List ℤ) (j : ℕ) := l[j]?.getD 0
def step (z : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | y, x::l => (z*x+y)%67 :: step z x l

def byRoots : List ℤ → List ℤ → List ℤ
  | [], l => l
  | z::zs, l => step z 0 (byRoots zs l)

def action (a : Code) (l : List ℤ) := (byRoots a.roots l).map fun x ↦ (x*a.u)%67

theorem step_len (z y : ℤ) (l : List ℤ) : (step z y l).length = l.length := by
  induction l generalizing y <;> simp [step, *]

theorem roots_len (zs l : List ℤ) : (byRoots zs l).length = l.length := by
  induction zs <;> simp [byRoots,step_len, *]

theorem step_zero (z y : ℤ) (l : List ℤ) (h : 0 < l.length) :
    atI (step z y l) 0 = (z * atI l 0 + y)%67 := by
  cases l <;> simp_all [atI,step]

theorem step_succ (z y : ℤ) (l : List ℤ) (j : ℕ) (h : j+1 < l.length) :
    atI (step z y l) (j+1) = (z * atI l (j+1) + atI l j)%67 := by
  induction j generalizing y l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons x l => exact step_zero z x l (by simp at h; omega)
  | succ j ih =>
    cases l with
    | nil => simp at h
    | cons x l => exact ih x l (by simp at h; omega)

noncomputable section
def Represents (A : PowerSeries ℚ) (l : List ℤ) : Prop :=
  ∀ j < l.length, Near (coeff j A) (atI l j)

def jet (l : List ℤ) : PowerSeries ℚ := mk fun j ↦ (atI l j:ℚ)
theorem jet_rep (l : List ℤ) : Represents (jet l) l := by
  intro j _
  simp [Near,jet]

theorem near_add {x y z w : ℚ} (h : Near x y) (g : Near z w) : Near (x+z) (y+w) := by
  unfold Near; rw [add_sub_add_comm]
  exact (localNorm_add _ _).trans_lt (max_lt h g)

namespace Represents
variable {A U : PowerSeries ℚ} {l : List ℤ}

theorem linear (h : Represents A l) (z : ℤ) :
    Represents (lin 1 z * A) (step z 0 l) := by
  intro j hj
  rw [step_len] at hj
  simp only [lin,Nat.cast_one,map_one,one_mul,add_mul,map_add,coeff_C_mul]
  have hm := close_product (localNorm_int (p := P) z) (localNorm_int (atI l j))
    (show Near (z:ℚ) z by simp [Near]) (h j hj)
  cases j with
  | zero =>
    rw [step_zero z 0 l hj, add_zero, coeff_zero_eq_constantCoeff_apply (X * A), map_mul,
      constantCoeff_X,zero_mul,add_zero]
    refine chain hm ?_
    rw [← Int.cast_mul]
    exact mod_close _
  | succ j =>
    rw [step_succ z 0 l j hj, coeff_succ_X_mul]
    refine chain (near_add hm (h j (by omega))) ?_
    rw [← Int.cast_mul, ← Int.cast_add]
    exact mod_close _

theorem factors (h : Represents A l) (zs : List ℤ) :
    Represents (roots zs * A) (byRoots zs l) := by
  induction zs with
  | nil => simpa only [roots,one_mul,byRoots] using h
  | cons z zs ih =>
    rw [roots, mul_assoc]
    exact ih.linear _

theorem with_unit (h : Represents A l) {a : Code} (hu : UnitReduction P U)
    (hc : Near (coeff 0 U) a.u) :
    Represents (A * (roots a.roots * U)) (action a l) := by
  rw [mul_comm (roots _), ← mul_assoc, mul_comm _ (roots _), ← mul_assoc]
  have hr := h.factors a.roots
  intro j hj
  rw [action,List.length_map] at hj
  have ha (i : ℕ) (hi : i < (byRoots a.roots l).length) :=
    localNorm_of_close (hr i hi) (localNorm_int _)
  refine chain (hu.tail _ j (fun i hi ↦ ha i (hi.trans hj))) ?_
  refine chain (close_product (ha j hj) (localNorm_int _) (hr j hj) hc) ?_
  rw [← Int.cast_mul]
  simp only [atI, action, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]
  exact mod_close _

end Represents
end
end FifteenBeta.IntervalSeed
