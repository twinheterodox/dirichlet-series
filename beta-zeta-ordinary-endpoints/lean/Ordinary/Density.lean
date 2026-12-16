module

public import Ordinary.Arithmetic

@[expose] public section
noncomputable section
namespace Ordinary
open Polynomial

theorem on_line {ι : Type} (P : MvPolynomial ι Dyadic)
    (f : Dyadic → ι → Dyadic) (hf : ∀ i, ∃ q : Dyadic[X], ∀ z, q.eval z = f z i)
    (h : {z | MvPolynomial.eval (f z) P = 0}.Infinite) (z : Dyadic) :
    MvPolynomial.eval (f z) P = 0 := by
  have aux (p : MvPolynomial ι Dyadic) :
      ∃ q : Dyadic[X], ∀ x, q.eval x = MvPolynomial.eval (f x) p := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C c,by simp⟩
    | add p r ih ik =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨s,hs⟩ := ik
      exact ⟨q+s,by simp [hq,hs]⟩
    | mul_X p i ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨s,hs⟩ := hf i
      exact ⟨q*s,by simp [hq,hs]⟩
  obtain ⟨q,hq⟩ := aux P
  have he := q.eq_zero_of_infinite_isRoot (by simpa only [IsRoot,hq] using h)
  rw [← hq,he,eval_zero]

variable {N : ℕ} {H : GroupData N}
abbrev Test (N : ℕ) := MvPolynomial (Option (Fin N)) Dyadic

def zeroOn (H : GroupData N) (P : Test N) (t : Dyadic) (v : Fin N → Dyadic) :=
  ∀ u, H 1 u → MvPolynomial.eval (imagePoint t (v+u)) P = 0

theorem along_kernel (h : Arithmetic H) (P : Test N) (t : Dyadic)
    {w : Fin N → Dyadic} (hw : w ∈ space H) :
    ∀ (c : Dyadic) v, zeroOn H P t v → zeroOn H P t (v+c • w) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    intro c v hv u hu
    refine on_line P (fun z ↦ imagePoint t (v+z • w+u)) ?_ ?_ c
    · rintro (_|i)
      · exact ⟨C t,by simp [imagePoint]⟩
      exact ⟨C (v i)+X*C (w i)+C (u i),by simp [imagePoint];exact fun _ ↦ mul_comm _ _⟩
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=Dyadic))).mono
    rintro _ ⟨m,rfl⟩
    have hn : H 1 ((m:Dyadic) • w) := by
      induction m with
      | zero => simpa using h.2.1
      | succ m ih => simpa [add_smul] using h.left hw ih
    rw [Set.mem_ofPred_eq,add_assoc]
    exact hv _ (h.left hu hn)
  | zero =>
    intro c v hv
    simpa using hv
  | add x y _ _ hx hy =>
    intro c v hv
    rw [smul_add,← add_assoc]
    exact hy c _ (hx c _ hv)
  | smul r x _ hx =>
    intro c v hv
    rw [smul_smul]
    exact hx _ _ hv

theorem image_dense (h : Arithmetic H) (hs : ∀ i, ¬SplitsAt H i) : DenseImage H := by
  intro P hP
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let y : Fin N → Dyadic := fun i ↦ x (some i)
  have hx : x = imagePoint (x none) y := by ext (_|i) <;> rfl
  rw [hx]
  refine on_line P (fun z ↦ imagePoint z y) ?_ ?_ _
  · rintro (_|i)
    · exact ⟨X,by simp [imagePoint]⟩
    exact ⟨C (y i),by simp [imagePoint]⟩
  apply h.1.mono
  rintro t ⟨v,hv⟩
  have hw : y-v ∈ space H := by rw [full_kernel h hs]; trivial
  have hz : zeroOn H P t v := fun u hu ↦ hP _ _ (h.left hu hv)
  have he := along_kernel h P t hw 1 v hz 0 h.2.1
  simpa using he

end Ordinary
