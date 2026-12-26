module
public import MobiusGap.Local
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! Inversion acts on the finite vectors at each prime. It need not map
the set of globally admissible inputs to itself. -/

variable {ν μ : AF} {p : ℕ} {x : ℕ → ℂ}

theorem inverse_mult (hν : ν.IsMultiplicative) (hi : ν*μ = 1) :
    μ.IsMultiplicative := by
  have hz : μ 1 = 1 := by
    have h := congrArg (fun a : AF => a 1) hi
    simpa [ArithmeticFunction.mul_apply_one,hν.1] using h
  let g := assemble (powers μ)
  have hg : g.IsMultiplicative := assemble_mult _
  have he : ν * g = 1 := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (hν.mul hg) _ ArithmeticFunction.isMultiplicative_one).mpr
    intro p i hp
    have ha : powers g p = powers μ p :=
      funext fun j => assemble_pow _ hp (by simp [powers,hz]) j
    have h : powers (ν*g) p = powers (ν*μ) p := by
      rw [← action_powers _ _ hp,ha,action_powers _ _ hp]
    rw [hi] at h
    exact congrFun h i
  have he' : μ = g := by
    calc
      μ = μ * (ν*g) := by rw [he,mul_one]
      _ = g := by rw [← mul_assoc,mul_comm μ,hi,one_mul]
  rwa [he']

theorem inverse_prime (hν : ν.IsMultiplicative) (hi : ν*μ = 1) (hp : p.Prime) :
    μ p = -ν p := by
  have h := convolution_pow ν μ hp 1
  rw [hi,pow_one,ArithmeticFunction.one_apply_ne hp.ne_one] at h
  simp [sum_range_succ,(inverse_mult hν hi).1,hν.1] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

theorem inverse_action (hi : ν*μ = 1) (hp : p.Prime) (hx : x 0 = 1) :
    action μ p (action ν p x) = x := by
  let g := assemble fun _ => x
  have he : powers g p = x := funext fun i => assemble_pow _ hp hx i
  rw [← he,action_powers _ _ hp,action_powers _ _ hp,← mul_assoc,mul_comm μ,hi,one_mul]

theorem inverse_le (hν : ν.IsMultiplicative) (hi : ν*μ = 1) (hp : p.Prime) (h : ℕ) :
    minimum μ p h ≤ minimum ν p h := by
  obtain ⟨x,hx,he⟩ := (least_min ν p h).1
  rw [← he]
  apply le_trans (min_le μ p h (action_zero hν hx p))
  rw [localCost,localCost,inverse_action hi hp hx,mul_comm,baseMass,baseMass,inverse_prime hν hi hp]
  simp

theorem inverse_approx (hν : ν.IsMultiplicative) (hi : ν*μ = 1) :
    approxBest ν = approxBest μ := by
  funext T
  apply prod_congr rfl
  intro p hp
  have h := (Nat.mem_primesBelow.mp hp).2
  exact le_antisymm (inverse_le (inverse_mult hν hi) (by rwa [mul_comm]) h _)
    (inverse_le hν hi h _)

end MobiusGap
