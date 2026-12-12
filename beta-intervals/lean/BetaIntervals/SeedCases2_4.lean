module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData4

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_84 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 22, 17, 51, 27, 62, 27, 55, 24, 12, 8, 0, 31,
  65, 5, 44, 54, 54, 13, 62, 17, 13, 13, 44, 48, 23, 9]
theorem check2_84 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨84,by decide⟩) 13 := by
  have h := contribution hq ⟨84,by decide⟩ (by decide) factors84 (l := jet2_84)
    (r := 13) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_85 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 29, 24, 52, 42, 62, 14, 4, 23, 50, 35,
  56, 47, 6, 45, 1, 32, 7, 7, 55, 65, 9, 51, 23, 5]
theorem check2_85 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨85,by decide⟩) 1 := by
  have h := contribution hq ⟨85,by decide⟩ (by decide) factors85 (l := jet2_85)
    (r := 1) (by decide +kernel)
  simpa only [Int.cast_one] using h

def jet2_86 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 35, 27, 40, 36, 50, 14, 56, 56,
  3, 22, 64, 54, 36, 41, 54, 61, 34, 22, 51, 35, 36, 27]
theorem check2_86 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨86,by decide⟩) 1 := by
  have h := contribution hq ⟨86,by decide⟩ (by decide) factors86 (l := jet2_86)
    (r := 1) (by decide +kernel)
  simpa only [Int.cast_one] using h

def jet2_87 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 26, 31, 45, 62, 55,
  23, 43, 25, 64, 3, 1, 4, 15, 28, 32, 9, 34, 58, 35]
theorem check2_87 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨87,by decide⟩) 47 := by
  have h := contribution hq ⟨87,by decide⟩ (by decide) factors87 (l := jet2_87)
    (r := 47) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
