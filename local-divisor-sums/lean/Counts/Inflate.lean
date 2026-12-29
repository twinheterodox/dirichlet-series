module
public import Counts.Layer
public import Counts.Unpredictable
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

def inflate (D : ℕ) (P : ℕ → Prop) (n : ℕ) :=
  ∃ d ∈ Icc 1 D, d ∣ n ∧ P (n/d)

theorem mass_inflate (D N : ℕ) (P : ℕ → Prop) :
    mass (Icc 1 N) (inflate D P) ≤ D * mass (Icc 1 N) P := by
  let R := fun d n ↦ d ∣ n ∧ P (n/d)
  have he : ∀ d ∈ Icc 1 D, mass (Icc 1 N) (R d) ≤ mass (Icc 1 N) P := by
    intro d _
    let : DecidablePred (R d) := fun _ ↦ Classical.propDecidable _
    unfold mass
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (· / d)
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos
        (Nat.div_dvd_of_dvd hp.1) hl,(Nat.div_le_self _ _).trans hu⟩,hp.2⟩
    · intro n hn m hm e
      change n / d = m / d at e
      have hd1 := (show R d n from (mem_filter.mp hn).2).1
      have hd2 := (show R d m from (mem_filter.mp hm).2).1
      exact (Nat.div_mul_cancel hd1).symm.trans
        ((congrArg (· * d) e).trans (Nat.div_mul_cancel hd2))
  apply (mass_cover R (T := Icc 1 D) (fun _ _ h ↦ h)).trans
  simpa using sum_le_sum he

theorem rare_inflate {P : ℕ → Prop} {δ : ℝ} (h : Rare δ P) (D : ℕ) :
    Rare (D*δ) (inflate D P) := by
  filter_upwards [h] with N hn
  rw [mul_assoc]
  exact (mass_inflate D N P).trans (mul_le_mul_of_nonneg_left hn (by positivity))

def limitSize (H : ℕ) := threshold ((H+1)*H)
def risk (H : ℕ) (A : Set ℕ) (u : ℕ) :=
  #u.primeFactors < limitSize H ∨ predicted H A u

private theorem uniform_risk {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ℕ, 0 < H ∧ ∀ᶠ N in atTop, ∀ A : Set ℕ, mass (Icc 1 N) (risk H A) ≤ δ * N := by
  obtain ⟨H,hH⟩ := exists_nat_gt (12/δ)
  have hp : 0 < H := by exact_mod_cast (lt_trans (by positivity) hH : (0:ℝ) < H)
  have h1 : (3:ℝ)/H ≤ δ/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).mp hH]
  refine ⟨H,hp,?_⟩
  filter_upwards [few_factors (show 0 < δ/2 by positivity) (limitSize H),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12/δ))] with N hn hn' A
  apply (mass_or _ _ _).trans
  apply (add_le_add hn (predicted_mass hp A N)).trans
  have h2 : 12 ≤ (N:ℝ)*δ := (div_le_iff₀ hδ).mp hn'
  rw [mul_add, ← mul_div_assoc, mul_comm (3:ℝ), mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)]

def radius (j : ℕ) := 3*(layer j).bound + 3*(layer (j-1)).bound

theorem choose_size (j : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ᶠ N in atTop, ∀ A : Set ℕ,
      mass (Icc 1 N) (inflate (radius j) (risk H A)) ≤ tol j * N := by
  have hp := tol_pos j
  obtain ⟨H, hH, hr⟩ := uniform_risk (show 0 < tol j / (radius j + (1:ℝ)) by positivity)
  refine ⟨H,hH,?_⟩
  filter_upwards [hr] with N hn A
  apply (mass_inflate _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (hn A) (by positivity : (0:ℝ) ≤ radius j)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℝ) ≤ N)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def size (j : ℕ) := (choose_size j).choose
theorem size_pos (j : ℕ) : 0 < size j := (choose_size j).choose_spec.1
def losses (j : ℕ) (A : Set ℕ) := inflate (radius j) (risk (size j) A)

theorem losses_bound (j : ℕ) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ, mass (Icc 1 N) (losses j A) ≤ tol j * N :=
  (choose_size j).choose_spec.2

end Counts
