module

public import BetaIntervals.SeedEval
public import UniformBeta.Criterion
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace UniformBeta
open FifteenBeta.IntervalSeed BetaCommon PoweredBeta
noncomputable section

abbrev F := ZMod 67

/-- Relation between a 67-integral rational and its residue. -/
def Red (x : ℚ) (z : F) : Prop := ∃ a : ℤ, (a:F) = z ∧ Near x a

namespace Red
variable {x y : ℚ} {a b : F}

theorem ofInt (i : ℤ) : Red i (i : F) := ⟨i,rfl,by simp [Near]⟩

theorem ofNat (i : ℕ) : Red i (i : F) := by exact_mod_cast ofInt i

theorem zero : Red 0 0 := by simpa using ofNat 0

theorem one : Red 1 1 := by simpa using ofNat 1

theorem ofNear (h : Near x y) (k : Red y a) : Red x a := by
  obtain ⟨i,hi,hj⟩ := k
  exact ⟨i,hi,chain h hj⟩

theorem close (h : Red x a) (g : Red y a) : Near x y := by
  obtain ⟨i,hi,hx⟩ := h
  obtain ⟨j,hj,hy⟩ := g
  have he : i % 67 = j % 67 := by
    exact (ZMod.intCast_eq_intCast_iff' i j 67).mp (hi.trans hj.symm)
  refine chain (chain hx (mod_close i)) (flip ?_)
  rw [he]
  exact chain hy (mod_close j)

theorem add (h : Red x a) (g : Red y b) : Red (x+y) (a+b) := by
  obtain ⟨i,rfl,hx⟩ := h
  obtain ⟨j,rfl,hy⟩ := g
  exact ⟨i+j,Int.cast_add ..,by rw [Int.cast_add]; exact near_add hx hy⟩

theorem neg (h : Red x a) : Red (-x) (-a) := by
  obtain ⟨i,rfl,hx⟩ := h
  exact ⟨-i,Int.cast_neg _,by rw [Int.cast_neg,Near,neg_sub_neg]; exact flip hx⟩

theorem sub (h : Red x a) (g : Red y b) : Red (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Red x a) (g : Red y b) : Red (x*y) (a*b) := by
  obtain ⟨i,rfl,hx⟩ := h
  obtain ⟨j,rfl,hy⟩ := g
  refine ⟨i*j,Int.cast_mul ..,?_⟩
  rw [Int.cast_mul]
  exact close_product (localNorm_of_close hx (localNorm_int _)) (localNorm_int _) hx hy

theorem pow (h : Red x a) (n : ℕ) : Red (x^n) (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℚ} {g : ι → F}
    (h : ∀ i ∈ s, Red (f i) (g i)) : Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

theorem cancel (h : Red (x*y) (a*b)) (g : Red y b) (hu : localNorm P y = 1) : Red x a := by
  have hw : Red (a.val:ℚ) a := by simpa only [ZMod.natCast_zmod_val] using ofNat a.val
  have hx := h.close (hw.mul g)
  rw [Near, ← sub_mul,localNorm_mul,hu,mul_one] at hx
  exact ofNear hx hw

theorem ne_zero (h : Red x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  have hw : Red (a.val:ℚ) a := by simpa only [ZMod.natCast_zmod_val] using ofNat a.val
  have hu : ¬ P ∣ a.val := Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero fun he ↦ ha (by rw [← ZMod.natCast_zmod_val a,he,Nat.cast_zero]))
    (ZMod.val_lt a)
  have ht := hw.close h
  rw [Near,sub_zero,localNorm_nat_unit hu] at ht
  exact lt_irrefl _ ht

end Red
end
end UniformBeta
