module

public import Ordinary.Kummer

@[expose] public section
noncomputable section
namespace Ordinary
open Polynomial

variable {N : ℕ} {H : GroupData N} {v w : Fin N → Dyadic} {t : Dyadic}

theorem Arithmetic.diff (h : Arithmetic H) (hv : H t v) (hw : H t w) :
    H 1 (v-w) := by
  obtain ⟨ht,hinv⟩ := h.2.2.1 _ _ hw
  have he := h.2.2.2 _ _ _ _ hv hinv
  have eq (i : Fin N) : eigen t i * eigen t⁻¹ i = 1 := by
    simp [eigen,ht]
  simpa [mul_inv_cancel₀ ht,mul_neg,← mul_assoc,eq,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using he

theorem Arithmetic.left (h : Arithmetic H) (hw : H 1 w) (hv : H t v) :
    H t (v+w) := by
  have he := h.2.2.2 _ _ _ _ hw hv
  rw [add_comm]
  simpa [eigen,Pi.add_def] using he

theorem Arithmetic.weight (h : Arithmetic H) (hv : H t v) (hw : H 1 w) :
    H 1 (fun i ↦ eigen t i * w i) := by
  have he := h.2.2.2 _ _ _ _ hv hw
  rw [mul_one] at he
  simpa [Pi.sub_def] using h.diff he hv

theorem Arithmetic.separate (h : Arithmetic H) (m n : ℕ) (hne : m ≠ n) :
    ∃ t v, H t v ∧ t^m ≠ t^n := by
  by_contra! hc
  have he : (X:Dyadic[X])^m = X^n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply h.1.mono
    rintro t ⟨v,hv⟩
    simpa using hc t v hv
  exact hne (by simpa using congrArg Polynomial.natDegree he)

def space (H : GroupData N) := Submodule.span Dyadic {v | H 1 v}

theorem Arithmetic.detected (h : Arithmetic H) (i : Fin N) (hs : ¬SplitsAt H i) :
    ∃ w, H 1 w ∧ w i ≠ 0 := by
  by_contra! hz
  obtain ⟨t,v,hv,he⟩ := h.separate (i.val+1) 0 (by omega)
  rw [pow_zero] at he
  have hn : 1-eigen t i ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  apply hs
  refine ⟨(1,v i/(1-eigen t i)), rfl, fun s w hw ↦ ?_⟩
  have a := h.2.2.2 _ _ _ _ hv hw
  have b := h.2.2.2 _ _ _ _ hw hv
  rw [mul_comm] at b
  have hc := hz _ (h.diff a b)
  simp only [Pi.sub_apply] at hc
  refine Prod.ext rfl ?_
  change w i*1 + eigen s i * (v i/(1-eigen t i)) = v i/(1-eigen t i)
  field_simp
  linear_combination -hc

theorem Arithmetic.stable (h : Arithmetic H) (hv : H t v) (hw : w ∈ space H) :
    (fun i ↦ eigen t i * w i) ∈ space H := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h.weight hv hx)
  | zero => rw [show (fun i : Fin N ↦ eigen t i * (0:Fin N → Dyadic) i) = 0 by ext; simp]
            exact (space H).zero_mem
  | add x y _ _ hx hy => simpa [Pi.add_def,mul_add] using (space H).add_mem hx hy
  | smul r x _ hx =>
    simpa [Pi.smul_def,mul_left_comm] using (space H).smul_mem r hx

end Ordinary
