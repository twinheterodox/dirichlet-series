module
public import Counts.Inflate
public import Counts.After
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Filter Topology

private theorem dyad_top : Tendsto (fun X : ℕ ↦ 2*X) atTop atTop :=
  tendsto_atTop_mono (fun x ↦ show id x ≤ 2*x by simp [id]; omega) tendsto_id

theorem chance_periodic {P : ℕ → Prop} {L : ℕ} (hp : Function.Periodic P L) (hL : 0 < L) :
    Tendsto (fun X ↦ chance X P) atTop (𝓝 (freq L P)) := by
  have h := freq_limit hp hL
  have hd := ((h.comp dyad_top).const_mul 2).sub h
  rw [show 2 * freq L P - freq L P = freq L P by ring] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with X hx
  have he : mass (Icc 1 (2*X)) P = mass (Icc 1 X) P + mass (Ioc X (2*X)) P := by
    have eq : Icc 1 (2*X) = Icc 1 X ∪ Ioc X (2*X) := by
      ext; simp; omega
    have hs : Disjoint (Icc 1 X) (Ioc X (2*X)) := by
      rw [disjoint_left]; simp; intros; omega
    rw [eq, mass_sum, mass_sum, mass_sum, sum_union hs]
  change 2 * freq (2*X) P - freq X P = _
  rw [chance_mass, freq, freq, he, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

def affected (j : ℕ) (A : Set ℕ) (n : ℕ) :=
  inflate 3 (layer j).paint n ∨ inflate 3 (layer j).fail n ∨ losses j A n

def nearby (k : ℕ) := Icc (k-1) (k+2)

def exceptional (k : ℕ) (A : Set ℕ) (n : ℕ) :=
  ∃ j ∈ nearby k, affected j A n

theorem affected_bound (j : ℕ) : ∀ᶠ N in atTop, ∀ A,
    mass (Icc 1 N) (affected j A) ≤ 7 * tol j * N := by
  filter_upwards [rare_inflate (layer j).sparse 3, rare_inflate (layer j).misses 3,
    losses_bound j] with N ha hb hc A
  apply (mass_or _ _ _).trans
  apply (add_le_add ha ((mass_or _ _ _).trans (add_le_add hb (hc A)))).trans
  push_cast
  linarith

theorem exceptional_bound (k : ℕ) : ∀ᶠ X in atTop, ∀ A,
    chance X (exceptional k A) ≤ 56 * tol (k-1) := by
  have h : ∀ᶠ N in atTop, ∀ j ∈ nearby k, ∀ A, mass (Icc 1 N) (affected j A) ≤
      7 * tol j * N := (eventually_all_finset _).mpr fun i _ ↦ affected_bound i
  filter_upwards [dyad_top.eventually h, eventually_gt_atTop 0] with X hx hp A
  have ht := tol_pos (k-1)
  rw [chance_mass, div_le_iff₀ (by positivity)]
  have hs : Ioc X (2*X) ⊆ Icc 1 (2*X) := fun n hn ↦
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  apply (mass_cover (T := nearby k) (fun j ↦ affected j A) (fun _ _ h ↦ h)).trans
  calc
    _ ≤ ∑ _ ∈ nearby k, 7 * tol (k-1) * ((2*X:ℕ):ℝ) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hsub : mass (Ioc X (2*X)) (affected j A) ≤ mass (Icc 1 (2*X)) (affected j A) := by
        unfold mass
        exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
      apply (hsub.trans (hx j hj A)).trans
      have hl := tol_anti (mem_Icc.mp hj).1
      gcongr
    _ ≤ _ := by
      have hcard : (#(nearby k):ℝ) ≤ 4 := by
        exact_mod_cast (show #(nearby k) ≤ 4 by unfold nearby; rw [Nat.card_Icc]; omega)
      rw [sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 7*tol (k-1)*(2*X))).trans
      exact le_of_eq (by ring)

def control (k X : ℕ) : Prop :=
  (∀ A, chance X (exceptional k A) ≤ 56 * tol (k-1)) ∧
  chance X (gate k).hit ≤ targetRate + 2 * tol k ∧
  targetRate - tol k ≤ chance X (gate (k+2)).hit

theorem eventually_control (k : ℕ) : ∀ᶠ X in atTop, control k X := by
  have h (j : ℕ) : Tendsto (fun X ↦ chance X (gate j).hit) atTop (𝓝 (gate j).density) :=
    chance_periodic (gate j).periodic (gate j).pos
  have h1 : (gate k).density < targetRate + 2 * tol k := by
    linarith [(gate_bounds k).2, tol_pos k]
  have h2 : targetRate - tol k < (gate (k+2)).density := by
    linarith [(gate_bounds (k+2)).1, tol_pos k]
  exact (exceptional_bound k).and (((h k).eventually (ge_mem_nhds h1)).and
    ((h (k+2)).eventually (le_mem_nhds h2)))

end Counts
