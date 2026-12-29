module
public import Counts.Control
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

/-- Each cutoff leaves space to divide by the preceding test primes. -/
def cut : ℕ → ℕ
  | 0 => 1
  | k+1 => max (eventually_atTop.mp (eventually_control k)).choose
      ((3 * (layer k).bound + 3) * cut k)

theorem cut_space (k : ℕ) : (3 * (layer k).bound + 3) * cut k ≤ cut (k+1) := by
  rw [cut]; exact le_max_right _ _

theorem cut_triple (k : ℕ) : 3 * cut k ≤ cut (k+1) :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (cut_space k)

theorem cut_growth (k : ℕ) : k + 1 ≤ cut k := by
  induction k with
  | zero => simp [cut]
  | succ k ih => have := cut_triple k; omega

theorem cut_mono : Monotone cut := monotone_nat_of_le_succ fun k ↦ by
  have := cut_triple k; omega

theorem control_from {k X : ℕ} (h : cut (k+1) ≤ X) : control k X := by
  rw [cut] at h
  exact (eventually_atTop.mp (eventually_control k)).choose_spec X (le_of_max_le_left h)

def index (u : ℕ) := Nat.findGreatest (fun i ↦ cut i ≤ u) u

theorem index_lower {k u : ℕ} (h : cut k ≤ u) : k ≤ index u := by
  have hk := cut_growth k
  by_contra! hi
  exact Nat.findGreatest_is_greatest (P := fun i ↦ cut i ≤ u) hi (by omega) h

theorem index_cut {u : ℕ} (hu : 0 < u) : cut (index u) ≤ u :=
  Nat.findGreatest_spec (P := fun i ↦ cut i ≤ u) (Nat.zero_le u) (by rw [cut]; exact hu)

theorem index_upper {k u : ℕ} (hu : 0 < u) (h : u < cut (k+1)) : index u ≤ k := by
  by_contra! hh
  exact h.not_ge ((cut_mono hh).trans (index_cut hu))

def stage (X : ℕ) := index X - 1

theorem stage_top : Tendsto stage atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  filter_upwards [eventually_ge_atTop (cut (k+1))] with X h
  unfold stage
  have := index_lower h
  omega

theorem stage_bounds {X : ℕ} (hx : cut 1 ≤ X) :
    cut (stage X + 1) ≤ X ∧ X < cut (stage X + 2) := by
  have hp := cut_growth 1
  have h := index_lower hx
  unfold stage
  constructor
  · rw [Nat.sub_add_cancel h]; exact index_cut (by omega)
  · by_contra! e
    have := index_lower e
    omega

theorem draw_bounds {X n : ℕ} (hx : cut 1 ≤ X) (hn : n ∈ Ioc X (2*X)) :
    cut (stage X + 1) ≤ n ∧ n < cut (stage X + 3) := by
  obtain ⟨hl,hr⟩ := stage_bounds hx
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  have := cut_triple (stage X + 2)
  change 3 * cut (stage X + 2) ≤ cut (stage X + 3) at this
  constructor <;> omega

end Counts
