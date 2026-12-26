module
public import Mathlib
@[expose] public section

/-! Statements for A sharp uncertainty principle for Möbius inversion.
The two literature hypotheses are explicit arguments to the affected results. -/
noncomputable section
open Finset Filter Real
open scoped Topology

namespace MobiusGap

def Pair (f g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors, g d

def First (a : ℕ) (g : ℕ → ℂ) : Prop :=
  0 < a ∧ g a ≠ 0 ∧ ∀ n, 0 < n → n < a → g n = 0

def wt (s : ℝ) (n : ℕ) := (n : ℝ) ^ (-s)

def term (g : ℕ → ℂ) (s : ℝ) (n : ℕ) : ℝ := if g n = 0 then 0 else wt s n

def D (g : ℕ → ℂ) (s : ℝ) := ∑' n, term g s n

def supp (u : ℕ → ℂ) (x : ℝ) :=
  (Icc 1 ⌊x⌋₊).filter (fun n => u n ≠ 0)

def count (u : ℕ → ℂ) (x : ℝ) := ((supp u x).card : ℝ)

def rate (u : ℕ → ℂ) (α x : ℝ) := count u x * (log x)^α / x

def Bound (u : ℕ → ℂ) (α U : ℝ) := ∀ᶠ x in atTop, rate u α x ≤ U

def Upper (u : ℕ → ℂ) (α U : ℝ) := ∀ C : ℝ, U < C → Bound u α C

def Big (u : ℕ → ℂ) (α : ℝ) := ∃ C : ℝ, 0 < C ∧ Bound u α C

def Small (u : ℕ → ℂ) (α : ℝ) := Tendsto (rate u α) atTop (𝓝 0)

abbrev Classifier := ℕ → Bool

def pick (P : Classifier) (p : ℕ) : ℝ := if P p then 1 else 0

def frequency (P : Classifier) (N : ℕ) : ℝ := ∑ p ∈ N.primesBelow, pick P p

def balanced (P : Classifier) (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, |frequency P N - δ * N.primesBelow.card| ≤ C

abbrev AF := ArithmeticFunction ℂ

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

def short (p h : ℕ) (x : ℕ → ℂ) := ∑ i ∈ range (h+1), atPower p x i

def action (ν : AF) (p : ℕ) (x : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range (j+1), ν (p^(j-i)) * x i

def baseMass (ν : AF) (p : ℕ) := if ν p = 0 then (1:ℝ) else 1+r p

def localCost (ν : AF) (p h : ℕ) (x : ℕ → ℂ) :=
  short p h x * short p h (action ν p x) / baseMass ν p

def minimum (ν : AF) (p h : ℕ) := sInf (localCost ν p h '' {x | x 0 = 1})

def depth (T p : ℕ) := ⌊2 * log T / log p⌋₊

def approxBest (ν : AF) (T : ℕ) :=
  ∏ p ∈ (T+1).primesBelow, minimum ν p (depth T p)

def density (g : AF) : ℝ := limUnder atTop (fun x : ℝ => count g x / x)

def sqPart (ν : AF) : AF :=
  ⟨fun n => if Squarefree n then ν n else 0,by simp⟩

def delta (ν : AF) := density (sqPart ν)

def densityProd (g : AF) (N : ℕ) :=
  ∏ p ∈ N.primesBelow, (1-r p) * localMass p (powers g p)

def SannaDensity : Prop :=
  ∀ g : AF, g.IsMultiplicative →
    Tendsto (fun x : ℝ => count g x / x) atTop (𝓝 (density g)) ∧
    Tendsto (densityProd g) atTop (𝓝 (density g)) ∧
    (0 < density g ↔ Summable (fun p : ℕ => if p.Prime ∧ g p = 0 then r p else 0))

def admissible (g : AF) := g.IsMultiplicative ∧ Summable (term g 1)

def values (ν : AF) := (fun g : AF => density (ν*g) * D g 1) '' {g | admissible g}

def best (ν : AF) := sInf (values ν)

theorem exponentCriterion (hm : MultiplicativeMean) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∃ (f g : ℕ → ℂ) (a : ℕ), Pair f g ∧ First a g ∧ Big f α ∧ Big g β) ↔ α+β ≤ 1 := by
  sorry

theorem endpointObstruction (f g : ℕ → ℂ) (a : ℕ) (α β : ℝ)
    (h : Pair f g) (ha : First a g) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1) :
    ¬ (Small f α ∧ Big g β) ∧ ¬ (Big f α ∧ Small g β) := by
  sorry

theorem commonExponent (hm : MultiplicativeMean) (δ : ℝ) (hδ : 0 < δ) :
    (∃ (f g : ℕ → ℂ) (a : ℕ), Pair f g ∧ First a g ∧ Big f δ ∧ Big g δ) ↔ δ ≤ 1/2 := by
  sorry

theorem strictObstruction (f g : ℕ → ℂ) (a : ℕ) (α β U V : ℝ)
    (h : Pair f g) (ha : First a g) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hf : Upper f α U) (hg : Upper g β V) :
    6 * sin (π * α) / (π^3 * (a:ℝ)^2) < U * V := by
  sorry

theorem constantCriterion (hm : MultiplicativeMean) (a : ℕ) (α β U V : ℝ)
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hab : α+β=1) (hu : 0 < U) (hv : 0 < V) :
    (∃ f g, Pair f g ∧ First a g ∧ First a f ∧ Bound f α U ∧ Bound g β V) ↔
      6 * sin (π * α) / (π^3 * (a:ℝ)^2) < U * V := by
  sorry

theorem commonConstant (hm : MultiplicativeMean) (C : ℝ) (hc : 0 < C) :
    (∃ f g, Pair f g ∧ g 1 ≠ 0 ∧ Bound f (1/2) C ∧ Bound g (1/2) C) ↔
      √(6/π^3) < C := by
  sorry

theorem normalizedDensity (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    0 < delta ν ∧
    Tendsto (fun x : ℝ => count (sqPart ν) x / x) atTop (𝓝 (delta ν)) ∧
    (∀ g : AF, admissible g →
      Tendsto (fun x : ℝ => count (ν*g : AF) x / x) atTop (𝓝 (density (ν*g)))) ∧
    (values ν).Nonempty ∧ BddBelow (values ν) := by
  sorry

theorem densityApproximation (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) (T : ℕ) (ht : 2 ≤ T) :
    (∀ p : ℕ, p.Prime → p ≤ T →
      1 ≤ minimum ν p (depth T p) ∧
      IsLeast (localCost ν p (depth T p) '' {x | x 0 = 1}) (minimum ν p (depth T p))) ∧
    1 ≤ approxBest ν T ∧ approxBest ν T ≤ best ν / delta ν ∧
    best ν / delta ν ≤ exp (4/(T:ℝ)) * approxBest ν T := by
  sorry

theorem densityLimit (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    Tendsto (approxBest ν) atTop (𝓝 (best ν / delta ν)) ∧
    best ν = delta ν * limUnder atTop (approxBest ν) := by
  sorry

theorem inverseInvariant (hs : SannaDensity) (ν : AF)
    (hν : ν.IsMultiplicative) (hd : 0 < density ν) :
    (∃ μ : AF, ν*μ = 1) ∧
    ∀ μ : AF, ν*μ = 1 → μ.IsMultiplicative ∧ 0 < density μ ∧
      delta ν = delta μ ∧ approxBest ν = approxBest μ ∧ best ν = best μ := by
  sorry

end MobiusGap
