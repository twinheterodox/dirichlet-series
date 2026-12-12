module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData4

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_84 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 53, 66, 60, 35, 23, 10, 40, 24, 51, 3,
  7, 63, 21, 52, 49, 21, 55, 13, 5, 22, 33, 9, 41, 4, 13, 63,
  47, 17, 32, 35, 16, 22, 24, 65, 6, 16, 24, 27, 10]
theorem check3_84 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨84,by decide⟩) 0 := by
  have h := contribution hq ⟨84,by decide⟩ (by decide) factors84 (l := jet3_84)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_85 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 8, 29, 65, 9, 66, 47,
  37, 13, 11, 37, 45, 51, 14, 17, 48, 41, 13, 31, 59, 13, 36, 39,
  37, 58, 10, 7, 33, 43, 18, 6, 18, 48, 28, 35, 53]
theorem check3_85 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨85,by decide⟩) 0 := by
  have h := contribution hq ⟨85,by decide⟩ (by decide) factors85 (l := jet3_85)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_86 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 43, 50, 39,
  26, 30, 34, 33, 30, 38, 65, 29, 56, 0, 0, 5, 3, 3, 63, 12,
  32, 37, 23, 12, 56, 30, 7, 2, 36, 61, 31, 38, 31]
theorem check3_86 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨86,by decide⟩) 0 := by
  have h := contribution hq ⟨86,by decide⟩ (by decide) factors86 (l := jet3_86)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_87 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62,
  25, 21, 64, 37, 3, 42, 50, 20, 44, 46, 9, 65, 63, 5, 30, 66,
  27, 56, 39, 24, 46, 1, 4, 58, 10, 3, 49, 7, 66]
theorem check3_87 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨87,by decide⟩) 0 := by
  have h := contribution hq ⟨87,by decide⟩ (by decide) factors87 (l := jet3_87)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

end FifteenBeta.IntervalSeed
