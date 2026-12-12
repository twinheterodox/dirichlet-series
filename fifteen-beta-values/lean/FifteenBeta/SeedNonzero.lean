module

public import FifteenBeta.SeedCases

@[expose] public section
noncomputable section
namespace FifteenBeta.Seed
open PoweredBeta hiding widths numerator filler trimmed poles seed expansion_exists
open Finset BetaCommon

def peaks : Finset (Pole 96) := {⟨77,by decide⟩,⟨78,by decide⟩,⟨79,by decide⟩,⟨80,by decide⟩}

theorem peak_mem (i : Pole 96) : i ∈ peaks ↔ peak i.val := by
  simp only [peaks,mem_insert,mem_singleton,Fin.ext_iff,peak]

theorem outside {q : ℕ} (hq : 0 < q) :
    Near ((P:ℚ)^(30*q) * (-seed hq)) (∑ i ∈ peaks, (P:ℚ)^(30*q) * part hq i) := by
  rw [Near,seed_eq,neg_neg,mul_sum,← sum_sdiff_eq_sub (subset_univ peaks)]
  exact localNorm_sum_lt_one _ _ fun i hi ↦ ordinary hq i (mt (peak_mem i).mpr (mem_sdiff.mp hi).2)

theorem combine {q : ℕ} (hq : 0 < q) {a b c d : ℚ}
    (ha : Near ((P:ℚ)^(30*q) * part hq ⟨77,by decide⟩) a)
    (hb : Near ((P:ℚ)^(30*q) * part hq ⟨78,by decide⟩) b)
    (hc : Near ((P:ℚ)^(30*q) * part hq ⟨79,by decide⟩) c)
    (hd : Near ((P:ℚ)^(30*q) * part hq ⟨80,by decide⟩) d) :
    Near ((P:ℚ)^(30*q) * (-seed hq)) (a+(b+(c+d))) := by
  refine chain (outside hq) ?_
  rw [peaks,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  exact near_add ha (near_add hb (near_add hc hd))

theorem of_residue {q : ℕ} (hq : 0 < q) {n : ℕ} (hn : ¬P ∣ n)
    (h : Near ((P:ℚ)^(30*q) * (-seed hq)) n) : seed hq ≠ 0 := by
  intro he
  have hu := localNorm_nat_unit (p := P) hn
  have hf := flip h
  rw [Near,he,neg_zero,mul_zero,sub_zero,hu] at hf
  exact (lt_irrefl _) hf

theorem first (hq : 0 < 1) : seed hq ≠ 0 := by
  apply of_residue hq (n := 24) (by decide)
  have hh := combine hq (check1_77 hq) (check1_78 hq) (check1_79 hq) (check1_80 hq)
  norm_num at hh ⊢
  exact hh

end FifteenBeta.Seed
