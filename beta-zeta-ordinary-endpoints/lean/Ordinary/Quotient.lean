module

public import Ordinary.Fields
public import Ordinary.Winding

@[expose] public noncomputable section
namespace Ordinary
open Complex Real Finset

/-- Coefficients of a^j and a^j b. Every factor of either word has one of these shapes. -/
abbrev Words := (ℕ → ℂ) × (ℕ → ℂ)

def joinWords (x y : Words) : Words :=
  (fun j => ∑ r ∈ range (j+1), x.1 r * y.1 (j-r),
   fun j => x.2 j * y.1 0 + ∑ r ∈ range (j+1), x.1 r * y.2 (j-r))

def window (n : ℕ) (v : Words) := ∀ j, 0 < j → j ≤ n → v.1 j = 0

def project (n : ℕ) (v : Words) := (v.1 0, v.2 n)

def graded (t : ℂ) (v : Words) : Words :=
  (fun j => t^j * v.1 j, fun j => t^(j+1) * v.2 j)

def averaged (n : ℕ) : Words :=
  (fun j => average n (pureWord j), fun j => average n (mixedWord j))

/-- Comparison data before passage to the realization category. -/
def Presented (n : ℕ) (d : ℂ) : Prop :=
  (∑ m ∈ range (n+1), weight n m) = 1 ∧ window n (averaged n) ∧
  project n (averaged n) = (1,d) ∧
  (∀ v, window n v → ∀ t, window n (graded t v) ∧
    project n (graded t v) = (v.1 0,t^(n+1)*v.2 n)) ∧
  ∀ x v y, window n x → x.1 0 = 1 → window n v → window n y → y.1 0 = 1 →
    window n (joinWords (joinWords x v) y) ∧
    project n (joinWords (joinWords x v) y) = (v.1 0,v.2 n + (x.2 n + y.2 n)*v.1 0)

theorem collapse {n : ℕ} {x : Words} (hx : window n x) (f : ℕ → ℂ) {j : ℕ} (hj : j ≤ n) :
    ∑ r ∈ range (j+1), x.1 r * f (j-r) = x.1 0 * f j := by
  rw [sum_eq_single_of_mem 0 (by simp),Nat.sub_zero]
  intro r hr hn
  rw [mem_range] at hr
  rw [hx r (by omega) (by omega),zero_mul]

theorem join_window {n : ℕ} {x y : Words} (hx : window n x) (hy : window n y) :
    window n (joinWords x y) := by
  intro j hp hj
  simp only [joinWords,collapse hx y.1 hj,hy j hp hj,mul_zero]

theorem extension (n : ℕ) : Presented n (difference n) := by
  obtain ⟨h,hp,hm⟩ := winding n
  refine ⟨h,hp,Prod.ext ?_ hm,?_,?_⟩
  · simpa [project,averaged,pureWord,average,integral] using weights_complex n
  · intro v hv t
    refine ⟨fun j hp hj => ?_,by simp [project,graded]⟩
    simp [graded,hv j hp hj]
  intro x v y hx h1 hv hy h2
  have h := join_window hx hv
  refine ⟨join_window h hy,?_⟩
  change ((∑ r ∈ range (0+1), (joinWords x v).1 r * y.1 (0-r)),
    (joinWords x v).2 n * y.1 0 + ∑ r ∈ range (n+1), (joinWords x v).1 r * y.2 (n-r)) = _
  rw [collapse h y.2 le_rfl]
  simp [h2,joinWords,collapse hx v.2 le_rfl,h1]
  ring

end Ordinary
