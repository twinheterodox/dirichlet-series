module
public import MobiusGap.Multiplicative
@[expose] public section

/-! We state the bounded-discrepancy case of the multiplicative set mean
value theorem as an explicit external input. No particular partition,
convolution identity or choice of constants is part of this input. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

def r (p : ℕ) := (p : ℝ)⁻¹

def atPower (p : ℕ) (u : ℕ → ℂ) (i : ℕ) := if u i = 0 then 0 else r p ^ i

def powers (u : AF) (p : ℕ) (j : ℕ) := u (p^j)

def localMass (p : ℕ) (x : ℕ → ℂ) := ∑' i, atPower p x i

def flag (u : AF) (p : ℕ) : Bool := decide (u p ≠ 0)

def eulerMean (δ : ℝ) (u : AF) (N : ℕ) : ℝ :=
  ∏ p ∈ N.primesBelow, localMass p (powers u p) * (1-r p)^δ

def MultiplicativeMean : Prop :=
  ∀ (u : AF) (δ : ℝ), u.IsMultiplicative → 0 < δ → δ < 1 → balanced (flag u) δ →
    ∃ b : ℝ, 0 < b ∧ Tendsto (eulerMean δ u) atTop (𝓝 b) ∧
      Tendsto (rate u (1-δ)) atTop (𝓝 (b / Gamma δ))

variable {p : ℕ} {P : Classifier} {δ : ℝ}

theorem r_pos (hp : p.Prime) : 0 < r p := inv_pos.mpr (by exact_mod_cast hp.pos)

theorem r_lt (hp : p.Prime) : r p < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem power_sum (hp : p.Prime) (x : ℕ → ℂ) : Summable (atPower p x) :=
  Summable.of_nonneg_of_le (fun i => by unfold atPower; split; exacts [le_rfl,pow_nonneg (r_pos hp).le _])
    (fun i => by unfold atPower; split; exacts [pow_nonneg (r_pos hp).le _,le_rfl])
    (summable_geometric_of_lt_one (r_pos hp).le (r_lt hp))

theorem flag_input (hp : p.Prime) (P : Classifier) : flag (input P) p = P p := by
  have e := input_pow P hp 1
  rw [pow_one] at e
  cases h : P p <;> simp [flag,e,h]

theorem flag_output (hp : p.Prime) (P : Classifier) : flag (output P) p = !(P p) := by
  have e := output_pow P hp 1
  rw [pow_one] at e
  cases h : P p <;> simp [flag,e,h]

theorem balanced.congr (h : balanced P δ) {Q : Classifier}
    (he : ∀ p : ℕ, p.Prime → Q p = P p) : balanced Q δ := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun N => ?_⟩
  have he' : frequency Q N = frequency P N := by
    apply sum_congr rfl
    intro p hp
    rw [pick,pick,he p (Nat.mem_primesBelow.mp hp).2]
  rw [he']
  exact hC N

theorem mass_input (hp : p.Prime) (P : Classifier) :
    localMass p (powers (input P) p) = if P p then 1+r p else 1 := by
  rw [localMass, (power_sum hp _).tsum_eq_zero_add,tsum_eq_single 0]
  · simp only [atPower,powers,input_pow P hp]
    cases P p <;> simp
  · intro i hi
    simp [atPower,powers,input_pow P hp,hi]

theorem mass_output (hp : p.Prime) (P : Classifier) :
    localMass p (powers (output P) p) = if P p then 1 else (1-r p)⁻¹ := by
  cases he : P p
  · simpa [localMass,atPower,powers,output_pow P hp,he] using
      tsum_geometric_of_lt_one (r_pos hp).le (r_lt hp)
  · rw [localMass,tsum_eq_single 0]
    · simp [atPower,powers,(output_mult P).1]
    · intro i hi
      simp [atPower,powers,output_pow P hp,he,hi]

end MobiusGap
