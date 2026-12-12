module

public import PoweredBeta.SeedCases

@[expose] public section
noncomputable section
namespace PoweredBeta.Seed
open Finset BetaCommon

def peaks : Finset (Pole 480) := {⟨371,by decide⟩,⟨372,by decide⟩,⟨377,by decide⟩,⟨378,by decide⟩}

theorem peak_mem (i : Pole 480) : i ∈ peaks ↔ peak i.val := by
  simp only [peaks,mem_insert,mem_singleton,Fin.ext_iff,peak]

theorem outside {q : ℕ} (hq : 0 < q) :
    Near ((P:ℚ)^(46*q) * (-seed hq)) (∑ i ∈ peaks, (P:ℚ)^(46*q) * part hq i) := by
  rw [Near,seed_eq,neg_neg,mul_sum,← sum_sdiff_eq_sub (subset_univ peaks)]
  exact localNorm_sum_lt_one _ _ fun i hi ↦ ordinary hq i (mt (peak_mem i).mpr (mem_sdiff.mp hi).2)

theorem combine {q : ℕ} (hq : 0 < q) {a b c d : ℚ}
    (ha : Near ((P:ℚ)^(46*q) * part hq ⟨371,by decide⟩) a)
    (hb : Near ((P:ℚ)^(46*q) * part hq ⟨372,by decide⟩) b)
    (hc : Near ((P:ℚ)^(46*q) * part hq ⟨377,by decide⟩) c)
    (hd : Near ((P:ℚ)^(46*q) * part hq ⟨378,by decide⟩) d) :
    Near ((P:ℚ)^(46*q) * (-seed hq)) (a+(b+(c+d))) := by
  refine chain (outside hq) ?_
  rw [peaks,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  exact near_add ha (near_add hb (near_add hc hd))

theorem of_residue {q : ℕ} (hq : 0 < q) {n : ℕ} (hn : ¬P ∣ n)
    (h : Near ((P:ℚ)^(46*q) * (-seed hq)) n) : seed hq ≠ 0 := by
  intro he
  have hu := localNorm_nat_unit (p := P) hn
  have hf := flip h
  rw [Near,he,neg_zero,mul_zero,sub_zero,hu] at hf
  exact (lt_irrefl _) hf

theorem first (hq : 0 < 1) : seed hq ≠ 0 := by
  apply of_residue hq (n := 808) (by decide)
  have hh := combine hq (check1_371 hq) (check1_372 hq) (check1_377 hq) (check1_378 hq)
  norm_num only [Nat.cast_ofNat, show (207:ℚ)+(197+(197+207)) = 808 by norm_num] at hh ⊢
  exact hh

theorem square (hq : 0 < 2) : seed hq ≠ 0 := by
  apply of_residue hq (n := 262) (by decide)
  have hh := combine hq (check2_371 hq) (check2_372 hq) (check2_377 hq) (check2_378 hq)
  norm_num only [Nat.cast_ofNat, show (53:ℚ)+(78+(78+53)) = 262 by norm_num] at hh ⊢
  exact hh

theorem cube (hq : 0 < 3) : seed hq ≠ 0 := by
  apply of_residue hq (n := 590) (by decide)
  have hh := combine hq (check3_371 hq) (check3_372 hq) (check3_377 hq) (check3_378 hq)
  norm_num only [Nat.cast_ofNat, show (55:ℚ)+(240+(240+55)) = 590 by norm_num] at hh ⊢
  exact hh

end PoweredBeta.Seed
