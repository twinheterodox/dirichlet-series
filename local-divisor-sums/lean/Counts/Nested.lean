module
public import Counts.Sift
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

open Real Filter Topology

def narrower (F G : Gate) := ∀ n, F.hit n → G.hit n

private theorem siftMany {δ : ℝ} (S : Finset ℕ) (G : Gate) (hg : targetRate ≤ G.density)
    (h : ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ (1:ℝ)/p ≤ δ ∧ Stable G.hit p) :
    ∃ F : Gate, narrower F G ∧ targetRate ≤ F.density ∧
      (F.density ≤ targetRate + δ ∨ F.density ≤ G.density * exp (-Pool.loadSum S)) := by
  induction S using Finset.induction_on generalizing G with
  | empty => exact ⟨G, fun _ e ↦ e, hg, .inr (by simp [Pool.loadSum])⟩
  | @insert p S hp ih =>
    obtain ⟨hpr, hl, hb, he⟩ := h p (mem_insert_self _ _)
    let D := G.sift p hpr hl
    have hd : D.density = G.density * (1 - 1 / p) := Gate.sift_density hpr hl he
    by_cases hsmall : D.density < targetRate
    · refine ⟨G, fun _ e ↦ e, hg, .inl ?_⟩
      have hle : G.density ≤ 1 := freq_le_one G.pos _
      nlinarith [mul_le_mul_of_nonneg_right hle (show (0:ℝ) ≤ 1 / p by positivity)]
    have h' : ∀ q ∈ S, Nat.Prime q ∧ 3 < q ∧ (1:ℝ)/q ≤ δ ∧ Stable D.hit q := by
      intro q hq
      obtain ⟨hq', hr, hδ, hh⟩ := h q (mem_insert_of_mem hq)
      exact ⟨hq',hr,hδ,Gate.stable_sift hq' (by rintro rfl; contradiction) hh⟩
    obtain ⟨F,hf,hF,hb'⟩ := ih D (le_of_not_gt hsmall) h'
    refine ⟨F,fun n h' ↦ (hf n h').1,hF,hb'.imp_right (fun hrem ↦ hrem.trans ?_)⟩
    have hh : 1 - (1:ℝ)/p ≤ exp (-(1/(p:ℝ))) := by linarith [add_one_le_exp (-(1/(p:ℝ)))]
    rw [hd, Pool.loadSum, Pool.loadSum, sum_insert hp, neg_add, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (rate_pos.le.trans hg))
      (exp_pos _).le

theorem thinGate {δ : ℝ} (hδ : 0 < δ) (G : Gate) (hg : targetRate ≤ G.density) :
    ∃ F : Gate, narrower F G ∧ targetRate ≤ F.density ∧ F.density ≤ targetRate + δ := by
  obtain ⟨Y,hy⟩ := exists_nat_gt (1/δ)
  obtain ⟨S, hp, ha, hm, _⟩ := Pool.fresh (r := 1) zero_lt_one (max 3 (max G.bound Y))
  have h : ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ (1:ℝ)/p ≤ δ ∧ Stable G.hit p := by
    intro p hh
    have hl := ha p hh
    refine ⟨hp p hh, by omega, ?_, G.large _ (hp p hh) (by omega)⟩
    have hy' : 1/δ < p := hy.trans (by exact_mod_cast (by omega : Y < p))
    exact (div_le_iff₀' (by exact_mod_cast (by omega : 0 < p))).mpr
      ((div_lt_iff₀ hδ).mp hy').le
  obtain ⟨F,hf,ht,hb⟩ := siftMany S G hg h
  refine ⟨F,hf,ht,hb.elim id fun he ↦ ?_⟩
  calc
    F.density ≤ _ := he
    _ ≤ 1 * exp (-1) := mul_le_mul (freq_le_one G.pos _) (exp_le_exp.mpr (neg_le_neg hm))
      (exp_pos _).le zero_le_one
    _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_right hδ.le

def tol (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)
theorem tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity
theorem tol_anti : Antitone tol := by
  intro i j h
  unfold tol
  gcongr

theorem tol_limit : Tendsto tol atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)

def descend (k : ℕ) (G : {G : Gate // targetRate ≤ G.density}) :
    {G : Gate // targetRate ≤ G.density} :=
  ⟨(thinGate (tol_pos k) G.val G.property).choose,
    (thinGate (tol_pos k) G.val G.property).choose_spec.2.1⟩

def gates : ℕ → {G : Gate // targetRate ≤ G.density}
  | 0 => ⟨firstGate, firstGate_rate⟩
  | k+1 => descend k (gates k)

def gate (k : ℕ) := (gates (k+1)).val

theorem gate_bounds (k : ℕ) :
    targetRate ≤ (gate k).density ∧ (gate k).density ≤ targetRate + tol k :=
  ⟨(gates (k+1)).property, (thinGate (tol_pos k) (gates k).val (gates k).property).choose_spec.2.2⟩

theorem gate_nested {i j : ℕ} (h : i ≤ j) : narrower (gate j) (gate i) := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ e ↦ e
  | succ j _ ih =>
    have he : narrower (gate (j+1)) (gate j) :=
      (thinGate (tol_pos (j+1)) (gates (j+1)).val (gates (j+1)).property).choose_spec.1
    exact fun n hn ↦ ih n (he n hn)

end Counts
