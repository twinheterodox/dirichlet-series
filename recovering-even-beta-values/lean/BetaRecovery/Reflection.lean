module

public import BetaRecovery.Residues

@[expose] public section
noncomputable section
namespace BetaRecovery
open Polynomial Finset

theorem reflect (q : ℕ) (c : ℕ → ℕ → ℚ) (hc : localData q c)
    (j : ℕ) (hj : j < 18*q) : signed (fixedTable q c) (2*j) = 0 := by
  let f := fun a => weight (fixedTable q c) (2*j) a * (-1:ℚ)^a
  have h : ∑ a ∈ range 481, f a = ∑ a ∈ range 481, -f a := by
    refine sum_bij' (fun a _ => 480-a) (fun a _ => 480-a) ?_ ?_ ?_ ?_ ?_
    · intro a _; simp only [mem_range]; omega
    · intro a _; simp only [mem_range]; omega
    · intro a ha; have := mem_range.mp ha; omega
    · intro a ha; have := mem_range.mp ha; omega
    intro a ha
    have hb : 480-a+a = 480 := by have := mem_range.mp ha; omega
    have parity : (-1:ℚ)^(480-a) = (-1:ℚ)^a := by
      calc
        _ = (-1:ℚ)^((480-a)+2*a) := by rw [pow_add,Even.neg_one_pow (even_two_mul a), mul_one]
        _ = _ := by rw [show 480-a+2*a = 480+a by omega, pow_add]; norm_num
    have hv := (hc a ha).2.2 (2*j) (by rw [mem_range]; omega)
    simp [f,weight,fixedTable,hv,parity,pow_succ,Even.neg_one_pow (even_two_mul j)]
    ring
  rw [sum_neg_distrib] at h
  change ∑ a ∈ range 481, f a = 0
  linarith

theorem rep {q k d : ℕ} {c : ℕ → ℕ → ℚ} {A : ℤ[X]} (hc : localData q c)
    (hr : rowData q c A d k) (h : (rationalPoly A d).natDegree = k) (hk : k < 18*q) :
    presents (fixedTable q c) (rationalPoly A d) :=
  ⟨h.trans_lt hk, fun j hj => ⟨reflect q c hc j hj, (hr.2.2 j hj).symm⟩⟩

end BetaRecovery
