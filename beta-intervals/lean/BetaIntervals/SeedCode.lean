module

public import BetaIntervals.SeedOrder

@[expose] public section
namespace FifteenBeta.IntervalSeed
open PoweredBeta
open PowerSeries Finset BetaCommon

/-- Valuation extracted from a product, unit residue, and remaining linear factors. -/
structure Code where
  v : ℕ
  u : ℤ
  roots : List ℤ
  deriving DecidableEq, Repr

def Code.one : Code := ⟨0,1,[]⟩
def Code.mul (a b : Code) : Code :=
  ⟨a.v+b.v, (a.u*b.u)%67, a.roots ++ b.roots⟩
def Code.pow (a : Code) : ℕ → Code
  | 0 => Code.one
  | n+1 => a.mul (a.pow n)
def Code.linear (z : ℤ) : Code :=
  if z % 67 = 0 then ⟨1,1,[z/67]⟩ else ⟨0,z%67,[]⟩
def Code.prod {ι : Type} (l : List ι) (f : ι → Code) : Code :=
  l.foldr (fun i b ↦ (f i).mul b) Code.one

noncomputable section

abbrev Near (x y : ℚ) := localNorm P (x-y) < 1

theorem chain {x y z : ℚ} (h : Near x y) (g : Near y z) : Near x z := by
  unfold Near
  rw [← sub_add_sub_cancel x y z]
  exact (localNorm_add _ _).trans_lt (max_lt h g)

theorem flip {x y : ℚ} (h : Near x y) : Near y x := by
  simpa [Near,localNorm,norm_sub_rev] using h

theorem mod_close (z : ℤ) : Near z ((z%67 : ℤ):ℚ) := by
  have he : (z:ℚ) - ((z%67:ℤ):ℚ) = (P:ℚ) * ((z/67:ℤ):ℚ) := by
    rw [← Int.cast_sub, ← Int.cast_natCast, ← Int.cast_mul]
    congr 1; unfold P; omega
  unfold Near; rw [he]
  exact localNorm_mul_lt localNorm_self (localNorm_int _)

def roots : List ℤ → PowerSeries ℚ
  | [] => 1
  | z :: l => lin 1 z * roots l

theorem roots_append (l r : List ℤ) : roots (l++r) = roots l * roots r := by
  induction l <;> simp [*,roots,mul_assoc]

def Codes (A : PowerSeries ℚ) (a : Code) :=
  ∃ U, UnitReduction P U ∧ Near (coeff 0 U) a.u ∧
    A = C ((P:ℚ)^a.v) * (roots a.roots * U)

namespace Codes
variable {A B : PowerSeries ℚ} {a b : Code}

theorem one : Codes 1 Code.one :=
  ⟨1,UnitReduction.one,by simp [Near,Code.one],by simp [Code.one,roots]⟩

theorem mul (h : Codes A a) (g : Codes B b) : Codes (A*B) (a.mul b) := by
  obtain ⟨U,hU,hu,ha⟩ := h
  obtain ⟨V,hV,hv,hb⟩ := g
  refine ⟨U*V,hU.mul hV,?_,?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply]
    refine chain (close_product hU.unit.le (localNorm_int _) hu hv) ?_
    rw [← Int.cast_mul]
    exact mod_close _
  · rw [ha,hb]; simp only [Code.mul, roots_append, pow_add, map_mul]; ring

theorem pow (h : Codes A a) (n : ℕ) : Codes (A^n) (a.pow n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ']; exact h.mul ih

theorem linear (z : ℤ) : Codes (lin P z) (Code.linear z) := by
  rw [Code.linear]
  split
  · next hz =>
    have he : z = (P:ℤ)*(z/67) := by unfold P; omega
    refine ⟨1, UnitReduction.one, by simp [Near], ?_⟩
    simp only [roots, mul_one, pow_one]
    exact (congrArg (lin P) he).trans (Tracks.lin_scale P _)
  · next hz =>
    have hu : localNorm P (z:ℚ) = 1 := by
      have hn : ¬(P:ℤ) ∣ z := fun h ↦ hz (Int.emod_eq_zero_of_dvd h)
      rw [localNorm, Rat.cast_intCast, Padic.norm_intCast_eq_one_iff,
        Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
      exact (prime.out.coprime_iff_not_dvd.mpr
        (fun hd ↦ hn (by simpa using Int.natCast_dvd_natCast.mpr hd))).symm
    refine ⟨lin P z, UnitReduction.linear hu localNorm_self, ?_, by simp [roots]⟩
    simpa only [lin, coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_X,
      constantCoeff_C, mul_zero, add_zero] using mod_close z

theorem prod {ι : Type} (l : List ι) (f : ι → PowerSeries ℚ) (g : ι → Code)
    (h : ∀ i, Codes (f i) (g i)) : Codes (l.map f).prod (Code.prod l g) := by
  induction l with
  | nil => exact one
  | cons i l ih => exact (h i).mul ih

theorem range (n : ℕ) (f : ℕ → PowerSeries ℚ) (g : ℕ → Code)
    (h : ∀ i, Codes (f i) (g i)) : Codes (∏ i ∈ Finset.range n, f i) (Code.prod (List.range n) g) := by
  have hh := prod (List.range n) f g h
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range] at hh
  exact hh

end Codes
end
end FifteenBeta.IntervalSeed
