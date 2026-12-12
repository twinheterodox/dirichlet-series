module

public import BetaIntervals.SeedCases2_0
public import BetaIntervals.SeedCases3_0
public import BetaIntervals.SeedCases2_1
public import BetaIntervals.SeedCases3_1
public import BetaIntervals.SeedCases2_2
public import BetaIntervals.SeedCases3_2
public import BetaIntervals.SeedCases2_3
public import BetaIntervals.SeedCases3_3
public import BetaIntervals.SeedCases2_4
public import BetaIntervals.SeedCases3_4
public import BetaIntervals.SeedCases2_5
public import BetaIntervals.SeedCases3_5
public import BetaIntervals.SeedCases2_6
public import BetaIntervals.SeedCases3_6

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

noncomputable section
open PoweredBeta hiding widths numerator filler trimmed poles seed expansion_exists
open Finset BetaCommon

def peaks : Finset (Pole 96) := {
  ⟨68,by decide⟩,⟨69,by decide⟩,⟨70,by decide⟩,⟨71,by decide⟩,
  ⟨72,by decide⟩,⟨73,by decide⟩,⟨74,by decide⟩,⟨75,by decide⟩,
  ⟨76,by decide⟩,⟨77,by decide⟩,⟨78,by decide⟩,⟨79,by decide⟩,
  ⟨80,by decide⟩,⟨81,by decide⟩,⟨82,by decide⟩,⟨83,by decide⟩,
  ⟨84,by decide⟩,⟨85,by decide⟩,⟨86,by decide⟩,⟨87,by decide⟩,
  ⟨88,by decide⟩,⟨89,by decide⟩,⟨90,by decide⟩,⟨91,by decide⟩,
  ⟨92,by decide⟩,⟨93,by decide⟩,⟨94,by decide⟩,⟨95,by decide⟩}

theorem peak_mem (i : Pole 96) : i ∈ peaks ↔ peak i.val :=
  (show ∀ j : Pole 96, j ∈ peaks ↔ peak j.val by decide +kernel) i

theorem outside {q : ℕ} (hq : 0 < q) :
    Near ((P:ℚ)^(24*q) * (-seed hq)) (∑ i ∈ peaks, (P:ℚ)^(24*q) * part hq i) := by
  rw [Near,seed_eq,neg_neg,mul_sum,← sum_sdiff_eq_sub (subset_univ peaks)]
  exact localNorm_sum_lt_one _ _ fun i hi ↦ ordinary hq i (mt (peak_mem i).mpr (mem_sdiff.mp hi).2)

theorem combine {q : ℕ} (hq : 0 < q)
    {a68 a69 a70 a71 a72 a73 a74 a75 a76 a77 a78 a79 a80 a81 a82 a83 a84 a85 a86 a87 a88 a89 a90 a91 a92 a93 a94 a95 : ℚ}
    (h68 : Near ((P:ℚ)^(24*q) * part hq ⟨68,by decide⟩) a68)
    (h69 : Near ((P:ℚ)^(24*q) * part hq ⟨69,by decide⟩) a69)
    (h70 : Near ((P:ℚ)^(24*q) * part hq ⟨70,by decide⟩) a70)
    (h71 : Near ((P:ℚ)^(24*q) * part hq ⟨71,by decide⟩) a71)
    (h72 : Near ((P:ℚ)^(24*q) * part hq ⟨72,by decide⟩) a72)
    (h73 : Near ((P:ℚ)^(24*q) * part hq ⟨73,by decide⟩) a73)
    (h74 : Near ((P:ℚ)^(24*q) * part hq ⟨74,by decide⟩) a74)
    (h75 : Near ((P:ℚ)^(24*q) * part hq ⟨75,by decide⟩) a75)
    (h76 : Near ((P:ℚ)^(24*q) * part hq ⟨76,by decide⟩) a76)
    (h77 : Near ((P:ℚ)^(24*q) * part hq ⟨77,by decide⟩) a77)
    (h78 : Near ((P:ℚ)^(24*q) * part hq ⟨78,by decide⟩) a78)
    (h79 : Near ((P:ℚ)^(24*q) * part hq ⟨79,by decide⟩) a79)
    (h80 : Near ((P:ℚ)^(24*q) * part hq ⟨80,by decide⟩) a80)
    (h81 : Near ((P:ℚ)^(24*q) * part hq ⟨81,by decide⟩) a81)
    (h82 : Near ((P:ℚ)^(24*q) * part hq ⟨82,by decide⟩) a82)
    (h83 : Near ((P:ℚ)^(24*q) * part hq ⟨83,by decide⟩) a83)
    (h84 : Near ((P:ℚ)^(24*q) * part hq ⟨84,by decide⟩) a84)
    (h85 : Near ((P:ℚ)^(24*q) * part hq ⟨85,by decide⟩) a85)
    (h86 : Near ((P:ℚ)^(24*q) * part hq ⟨86,by decide⟩) a86)
    (h87 : Near ((P:ℚ)^(24*q) * part hq ⟨87,by decide⟩) a87)
    (h88 : Near ((P:ℚ)^(24*q) * part hq ⟨88,by decide⟩) a88)
    (h89 : Near ((P:ℚ)^(24*q) * part hq ⟨89,by decide⟩) a89)
    (h90 : Near ((P:ℚ)^(24*q) * part hq ⟨90,by decide⟩) a90)
    (h91 : Near ((P:ℚ)^(24*q) * part hq ⟨91,by decide⟩) a91)
    (h92 : Near ((P:ℚ)^(24*q) * part hq ⟨92,by decide⟩) a92)
    (h93 : Near ((P:ℚ)^(24*q) * part hq ⟨93,by decide⟩) a93)
    (h94 : Near ((P:ℚ)^(24*q) * part hq ⟨94,by decide⟩) a94)
    (h95 : Near ((P:ℚ)^(24*q) * part hq ⟨95,by decide⟩) a95) :
    Near ((P:ℚ)^(24*q) * (-seed hq))
      (a68+(a69+(a70+(a71+(a72+(a73+(a74+(a75+(a76+(a77+(a78+(a79+(a80+(a81+(a82+(a83+(a84+(a85+(a86+(a87+(a88+(a89+(a90+(a91+(a92+(a93+(a94+a95))))))))))))))))))))))))))) := by
  refine chain (outside hq) ?_
  rw [peaks]
  repeat' rw [sum_insert (by decide)]
  rw [sum_singleton]
  exact (near_add h68
    (near_add h69
    (near_add h70
    (near_add h71
    (near_add h72
    (near_add h73
    (near_add h74
    (near_add h75
    (near_add h76
    (near_add h77
    (near_add h78
    (near_add h79
    (near_add h80
    (near_add h81
    (near_add h82
    (near_add h83
    (near_add h84
    (near_add h85
    (near_add h86
    (near_add h87
    (near_add h88
    (near_add h89
    (near_add h90
    (near_add h91
    (near_add h92
    (near_add h93
    (near_add h94
    h95)))))))))))))))))))))))))))

theorem of_residue {q : ℕ} (hq : 0 < q) {n : ℕ} (hn : ¬P ∣ n)
    (h : Near ((P:ℚ)^(24*q) * (-seed hq)) n) : seed hq ≠ 0 := by
  intro he
  have hu := localNorm_nat_unit (p := P) hn
  have hf := flip h
  rw [Near,he,neg_zero,mul_zero,sub_zero,hu] at hf
  exact (lt_irrefl _) hf

theorem second (hq : 0 < 2) : seed hq ≠ 0 := by
  apply of_residue hq (n := 898) (by decide)
  have hh := combine hq
    (check2_68 hq) (check2_69 hq) (check2_70 hq) (check2_71 hq)
    (check2_72 hq) (check2_73 hq) (check2_74 hq) (check2_75 hq)
    (check2_76 hq) (check2_77 hq) (check2_78 hq) (check2_79 hq)
    (check2_80 hq) (check2_81 hq) (check2_82 hq) (check2_83 hq)
    (check2_84 hq) (check2_85 hq) (check2_86 hq) (check2_87 hq)
    (check2_88 hq) (check2_89 hq) (check2_90 hq) (check2_91 hq)
    (check2_92 hq) (check2_93 hq) (check2_94 hq) (check2_95 hq)
  norm_num at hh ⊢
  exact hh

theorem third (hq : 0 < 3) : seed hq ≠ 0 := by
  apply of_residue hq (n := 616) (by decide)
  have hh := combine hq
    (check3_68 hq) (check3_69 hq) (check3_70 hq) (check3_71 hq)
    (check3_72 hq) (check3_73 hq) (check3_74 hq) (check3_75 hq)
    (check3_76 hq) (check3_77 hq) (check3_78 hq) (check3_79 hq)
    (check3_80 hq) (check3_81 hq) (check3_82 hq) (check3_83 hq)
    (check3_84 hq) (check3_85 hq) (check3_86 hq) (check3_87 hq)
    (check3_88 hq) (check3_89 hq) (check3_90 hq) (check3_91 hq)
    (check3_92 hq) (check3_93 hq) (check3_94 hq) (check3_95 hq)
  norm_num at hh ⊢
  exact hh

end
end FifteenBeta.IntervalSeed
