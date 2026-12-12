module

public import PeriodicDirichlet.Matching
public import PeriodicDirichlet.ZeroCount
public import AsymptoticBeta.Scales

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open Finset Filter AsymptoticBeta
open scoped Topology
variable {D : ℕ} [NeZero D] {δ : ℕ} {f : ZMod D → ℚ}

theorem matching_lower (hf : f ≠ 0) (hm : Matches f δ) (hd : δ ≤ 1) (s : ℕ) :
    s ≤ 2 * count f δ s + 2 * D + 2 := by
  classical
  let T := (Icc 1 (s/2-1)).image fun j ↦ 2*j+δ
  have ht : T.card = s/2-1 := by
    unfold T
    rw [card_image_of_injective _ (by intro i j he;dsimp at he;omega)]
    simp
  have hb {j} (hj : j ∈ T) : 2 ≤ j ∧ j ≤ s ∧ j % 2 = δ := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    omega
  have hz := few_zeros hf (T.filter fun j ↦ L f j = 0) (by
    intro j hj
    exact ⟨(hb (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩)
  have hi : (T.filter fun j ↦ ¬L f j = 0).card ≤ count f δ s := by
    unfold count
    apply card_le_card
    intro j hj
    obtain ⟨hj,hne⟩ := mem_filter.mp hj
    obtain ⟨hl,hu,hj⟩ := hb hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,hj,matching_irrational hm hl hj hne⟩
  have h := card_filter_add_card_filter_not (s := T) (fun j ↦ L f j = 0)
  omega

theorem matching_eventually (D : ℕ) [NeZero D] (a : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ δ ≤ 1, ∀ f : ZMod D → ℚ, f ≠ 0 → Matches f δ →
      a * scale s ≤ (count f δ s:ℝ) := by
  have h := (cutoff_sq_over a).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    eventually_ge_atTop (4*D+8)] with s hs hu
  intro δ hd f hf hm
  change cutoff a s ^ 2 / s < (1:ℝ)/4 at hs
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hc : (s:ℝ) ≤ 2*(count f δ s:ℝ)+2*D+2 := by exact_mod_cast matching_lower hf hm hd s
  have hd' : 4*(D:ℝ)+8 ≤ s := by exact_mod_cast hu
  have ht := (div_lt_iff₀ hp).mp hs
  change cutoff a s ≤ _
  nlinarith [sq_nonneg (cutoff a s - 1)]

end PeriodicDirichlet
