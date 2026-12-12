module

public import GrowingPeriod.Weight
public import GrowingPeriod.Sparse

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset Real Filter
open scoped Topology
variable {P : Primes}

theorem half_bound (P V : Primes) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 < X →
      log (expense (indices P V X)) ≤ weight (indices P V X) * ((1+δ)*log X + K) := by
  obtain ⟨C,hC,hc⟩ := surcharge_bound (show 0 < δ/2 by positivity)
  obtain ⟨c,hpos,ht⟩ := shifts_height P
  let K := 2*C + (1+δ)*|log (5*c)|
  refine ⟨K,by unfold K; positivity,fun X hX ↦ ?_⟩
  have hx : 0 < X := by linarith
  have hp : ∀ n ∈ indices P V X, 0 < 5*n := fun n hn ↦
    Nat.mul_pos (by decide) (index_pos hx.le n hn)
  rw [expense,Nat.cast_prod,log_prod,weight,sum_mul]
  · refine sum_le_sum fun n hn ↦ (halfCharge_log (hp _ hn)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq := hp _ hn
    have hm : 5*n ∈ shifts 5 true P V X := by
      have h := index_pos hx.le n hn
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨n,hn,by simp [layer]⟩,by omega⟩
    have hl := log_le_log (by exact_mod_cast hq : (0:ℝ) < ↑(5*n:ℕ)) (ht 5 true V X hx.le _ hm)
    rw [Nat.cast_ofNat,log_mul (by positivity) hx.ne'] at hl
    have hl' := hl.trans (add_le_add_left (le_abs_self _) _)
    unfold K
    linarith [hc _ hq,mul_le_mul_of_nonneg_left hl' hδ.le]
  · exact fun n hn ↦ by exact_mod_cast (halfCharge_pos (hp n hn)).ne'

def full (P : Primes) (X : ℝ) := expense (indices P ∅ X) * expense (indices (P.erase two) {two} X)

theorem sparse_bound (hp : Disjoint P (primesOf 5)) (h : two ∈ P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 < X →
      log (full P X) ≤ X / 2 * (X * (gain P * 3) + 4 * width P ∅) * ((1+δ)*log X + K) := by
  obtain ⟨A,ha,ha'⟩ := half_bound P ∅ hδ
  obtain ⟨B,hb,hb'⟩ := half_bound (P.erase two) {two} hδ
  refine ⟨A+B,by positivity,fun X hX ↦ ?_⟩
  have hx : 0 ≤ X := by linarith
  have hpos (P V : Primes) : (expense (indices P V X):ℝ) ≠ 0 := by
    exact_mod_cast (expense_pos (S := indices P V X) (index_pos hx)).ne'
  rw [full,Nat.cast_mul,log_mul (hpos _ _) (hpos _ _)]
  have hl := log_pos hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_bound hp h hx) (by positivity))
  rw [total,add_mul]
  exact add_le_add ((ha' X hX).trans (mul_le_mul_of_nonneg_left (by linarith)
    (by unfold weight;positivity))) ((hb' X hX).trans (mul_le_mul_of_nonneg_left (by linarith)
    (by unfold weight;positivity)))

theorem sparse_eventually (hP : Disjoint P (primesOf 5)) (hh : two ∈ P)
    {d : ℝ} (hd : (gain P * 3) / 2 < d) :
    ∀ᶠ B : ℝ in atTop, log (full P B) ≤ d * B^2 * log B := by
  have hr := mul_pos (gain_pos P) (by norm_num : (0:ℝ) < 3)
  let δ := (d - (gain P * 3) / 2) / (gain P * 3)
  have hδ : 0 < δ := div_pos (by linarith) hr
  have hm : (gain P * 3) / 2 * (1 + δ) < d := by
    have he : δ * (gain P * 3) = d - (gain P * 3) / 2 := div_mul_cancel₀ _ hr.ne'
    linarith
  obtain ⟨K,_,hk⟩ := sparse_bound hP hh hδ
  have ht : Tendsto (fun B : ℝ ↦ (4 * width P ∅:ℝ) / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun B : ℝ ↦ K / log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have ht' := ((ht.const_add ((gain P * 3))).div_const 2).mul (hu.const_add (1+δ))
  rw [add_zero, add_zero] at ht'
  filter_upwards [eventually_gt_atTop (1:ℝ), ht'.eventually (gt_mem_nhds hm)] with B hB h
  have hb : 0 < B := by linarith
  have hl := log_pos hB
  refine (hk B hB).trans ?_
  change ((gain P * 3) + (4 * width P ∅:ℝ) / B) / 2 * (1 + δ + K / log B) < d at h
  have hd' : 0 < d := by linarith
  field_simp at h ⊢
  linarith

end GrowingPeriod.Selected
