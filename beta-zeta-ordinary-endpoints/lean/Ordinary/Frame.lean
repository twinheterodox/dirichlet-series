module

public import Ordinary.Quotient

@[expose] public section
noncomputable section
namespace Ordinary
open Complex

/-- Comparison in the Betti coordinates of a lift of 1 and the Tate generator. -/
def comparePair (n : ℕ) (d : ℂ) (s : ℚ × ℚ) : ℂ × ℂ :=
  ((s.1:ℂ),s.1*d+s.2*tau^(n+1))

def topWord (n : ℕ) : Words :=
  (0,fun j ↦ if j=n then tau^(n+1) else 0)

def liftPair (n : ℕ) (s : ℚ × ℚ) : Words :=
  (s.1:ℂ) • averaged n + (s.2:ℂ) • topWord n

/-- The stable window and its two-dimensional quotient. The action formulas
in Presented show that both the window and the kernel of projection in it
are stable under grading and the allowed path multipliers. -/
def Framed (n : ℕ) (d : ℂ) : Prop :=
  Presented n d ∧
  (∀ z : ℂ × ℂ, ∃ v, window n v ∧ project n v = z) ∧
  (∀ u v, window n u → window n v → ∀ t : ℂ,
    window n (u + t • v) ∧ project n (u + t • v) = project n u + t • project n v) ∧
  (∀ s, window n (liftPair n s) ∧ project n (liftPair n s) = comparePair n d s)

theorem frame_of_presented {n : ℕ} {d : ℂ} (h : Presented n d) : Framed n d := by
  refine ⟨h,?_,?_,?_⟩
  · intro z
    refine ⟨(fun j ↦ if j=0 then z.1 else 0,fun _ ↦ z.2),?_,by simp [project]⟩
    intro j hj _
    simp [hj.ne']
  · intro u v hu hv t
    exact ⟨fun j hj hj' ↦ by simp [hu j hj hj',hv j hj hj'],rfl⟩
  intro s
  have ha := h.2.2.1
  simp only [project,Prod.mk.injEq] at ha
  refine ⟨fun j hj hj' ↦ ?_,?_⟩
  · simp [liftPair,topWord,h.2.1 j hj hj']
  simp [liftPair,project,topWord,comparePair,ha.1,ha.2]

theorem quotient_matrix (n : ℕ) : Framed n (difference n) :=
  frame_of_presented (extension n)

end Ordinary
