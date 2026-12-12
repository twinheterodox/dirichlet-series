module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData3

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_80 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 54, 21, 17, 65, 32,
  56, 9, 20, 29, 43, 34, 39, 42, 13, 2, 54, 46, 33, 57, 39, 61,
  61, 66, 19, 64, 10, 30, 17, 14, 28, 43, 64, 23, 59, 4, 38, 52,
  50, 37, 52, 0, 64, 51, 9, 20, 26, 2, 24, 39, 42]
theorem check3_80 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨80,by decide⟩) 0 := by
  have h := contribution hq ⟨80,by decide⟩ (by decide) factors80 (l := jet3_80)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_81 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 45, 51,
  2, 12, 52, 26, 11, 6, 16, 43, 24, 19, 63, 43, 45, 8, 48, 59,
  2, 45, 14, 37, 17, 27, 32, 6, 34, 61, 35, 48, 42, 31, 49, 21,
  41, 65, 34, 22, 37, 33, 58, 33, 50, 0, 11, 26, 31]
theorem check3_81 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨81,by decide⟩) 0 := by
  have h := contribution hq ⟨81,by decide⟩ (by decide) factors81 (l := jet3_81)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_82 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 21, 16, 50, 39, 50, 32, 14, 36, 12, 46, 28, 15, 58, 32, 51,
  42, 6, 10, 49, 36, 0, 8, 6, 8, 38, 51, 28, 26, 20, 8, 62,
  27, 14, 31, 51, 5, 61, 16, 58, 45, 2, 31, 36, 31]
theorem check3_82 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨82,by decide⟩) 0 := by
  have h := contribution hq ⟨82,by decide⟩ (by decide) factors82 (l := jet3_82)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_83 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 42, 7, 48, 28, 62, 34, 12, 2, 53, 14, 4, 14, 30,
  59, 55, 40, 23, 54, 3, 40, 2, 32, 19, 39, 66, 35, 31, 32, 24,
  10, 2, 23, 46, 37, 11, 26, 36, 10, 10, 36, 45, 42]
theorem check3_83 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨83,by decide⟩) 0 := by
  have h := contribution hq ⟨83,by decide⟩ (by decide) factors83 (l := jet3_83)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

end FifteenBeta.IntervalSeed
