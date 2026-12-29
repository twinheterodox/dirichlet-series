module
public import Counts.Stream
public import Counts.Mass
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Prediction

def adjust (H u : ℕ) : ℕ :=
  if h : 0 < H then (H+1) * (forecast h (u-1) + 1) else 0

def predicted (H : ℕ) (A : Set ℕ) (u : ℕ) : Prop :=
  (count A u : ℤ) = value (adjust H) u

theorem adjust_bound {H : ℕ} (hH : 0 < H) (u : ℕ) :
    0 < adjust H u ∧ adjust H u ≤ (H+1)*H := by
  rw [adjust, dite_eq_left hH]
  exact ⟨by positivity, Nat.mul_le_mul_left _ (forecast_spec hH _).1⟩

theorem predicted_of_match {H u : ℕ} {A : Set ℕ} {c : ℕ → ℕ}
    (hc : allowed c) (hu : 0 < u) (h : c u = adjust H u)
    (he : count A u = table c u) : predicted H A u := by
  rw [predicted, he, table_eq hc hu, value, h, value]

/-- The bound holds for every prefix length and every choice of the set. -/
theorem predicted_card {H : ℕ} (hH : 0 < H) (A : Set ℕ) (N : ℕ) :
    #{u ∈ Icc 1 N | predicted H A u} ≤ 3 * (N/H + 1) := by
  let k := depth H N
  let S := prefixOf A k
  have hs : S ∈ (range k).powerset := mem_powerset.mpr (filter_subset _ _)
  have hb : cost H k N (stream hH N) S ≤ total H k N (stream hH N) :=
    single_le_sum (f := cost H k N (stream hH N)) (fun _ _ ↦ cost_nonneg _ _ _ _ _) hs
  have he : hits H k N (stream hH N) S ≤ 3 * (N/H + 1) :=
    (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hb.trans (total_power hH N))
  apply le_trans _ he
  unfold hits
  apply card_le_card_of_injOn (· - 1)
  · intro u hu
    obtain ⟨hu, hp⟩ := mem_filter.mp hu
    obtain ⟨hl, hle⟩ := mem_Icc.mp hu
    have hi : u-1 < N := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hi, A, rfl, ?_⟩
    change (count A (u-1+1) : ℤ) = target H (u-1+1) (stream hH N (u-1))
    rw [Nat.sub_add_cancel hl, stream_agree hH _ _ hi]
    simpa [predicted, value, adjust, hH, target] using hp
  · intro u hu v hv heq
    have := (mem_Icc.mp (mem_filter.mp hu).1).1
    have := (mem_Icc.mp (mem_filter.mp hv).1).1
    change u-1 = v-1 at heq
    omega

theorem predicted_mass {H : ℕ} (hH : 0 < H) (A : Set ℕ) (N : ℕ) :
    mass (Icc 1 N) (predicted H A) ≤ 3 * ((N:ℝ)/H + 1) := by
  have he : mass (Icc 1 N) (predicted H A) ≤ 3 * (((N/H:ℕ):ℝ) + 1) := by
    unfold mass
    exact_mod_cast predicted_card hH A N
  apply he.trans
  have hle : ((N/H:ℕ):ℝ) ≤ (N:ℝ)/H :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N H)
  gcongr

end Counts
