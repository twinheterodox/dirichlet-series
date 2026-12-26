module
public import MobiusGap.Tail
@[expose] public section

noncomputable section
open Finset Filter Real
open scoped Topology
namespace MobiusGap

/-! Natural densities and reciprocal sums in Theorem 7. Sanna's density
lemma is an explicit input for general multiplicative functions. -/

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

variable {ν g : AF} {p : ℕ}

theorem sq_mult (hν : ν.IsMultiplicative) : (sqPart ν).IsMultiplicative := by
  refine ⟨by simp [sqPart,hν.1],?_⟩
  intro a b hab
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b <;>
    simp [sqPart,Nat.squarefree_mul hab,ha,hb,hν.2 hab]

theorem sq_prime (ν : AF) (hp : p.Prime) : sqPart ν p = ν p := by
  simp [sqPart,hp.squarefree]

theorem sq_mass (hν : ν.IsMultiplicative) (hp : p.Prime) :
    localMass p (powers (sqPart ν) p) = baseMass ν p := by
  have hx : ∀ j, 1 < j → powers (sqPart ν) p j = 0 := by
    intro j hj
    simp [powers,sqPart,Nat.squarefree_pow_iff hp.ne_one (by omega : j ≠ 0),hj.ne']
  rw [mass_eq hp hx,short_one (by simp [powers,(sq_mult hν).1])]
  simp [powers,sq_prime _ hp,baseMass]

theorem density_pos_transfer (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hg : g.IsMultiplicative) (he : ∀ p : ℕ, p.Prime → (g p = 0 ↔ ν p = 0))
    (hd : 0 < density ν) : 0 < density g := by
  rw [(hs g hg).2.2]
  refine ((hs ν hν).2.2.mp hd).congr ?_
  intro p
  by_cases hp : p.Prime
  · simp [hp,he p hp]
  · simp [hp]

theorem delta_pos (hs : SannaDensity) (hν : ν.IsMultiplicative)
    (hd : 0 < density ν) : 0 < delta ν :=
  density_pos_transfer hs hν (sq_mult hν) (fun p hp => by rw [sq_prime _ hp]) hd

theorem reciprocal_prod (hg : admissible g) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, localMass p (powers g p)) atTop (𝓝 (D g 1)) := by
  have h1 : term g 1 1 = 1 := by simp [term,hg.1.1,wt]
  have h2 {a b : ℕ} (hc : a.Coprime b) : term g 1 (a*b) = term g 1 a * term g 1 b := by
    by_cases ha : g a = 0 <;> by_cases hb : g b = 0 <;>
      simp [term,hg.1.2 hc,ha,hb,wt_mul]
  have h0 : term g 1 0 = 0 := by simp [term]
  have hl := EulerProduct.eulerProduct h1 h2 hg.2.norm h0
  have ht (p j : ℕ) : term g 1 (p^j) = atPower p (powers g p) j := by
    simp only [term,wt,atPower,powers,r,inv_pow,Nat.cast_pow,rpow_neg_one]
  simpa only [ht,localMass,D] using hl

end MobiusGap
