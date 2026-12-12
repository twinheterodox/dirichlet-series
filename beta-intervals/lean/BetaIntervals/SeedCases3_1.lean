module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData1

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_72 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 42, 51, 16, 58, 37, 47, 62, 64, 18, 49, 39, 50, 3, 57,
  56, 25, 46, 0, 62, 57, 37, 58, 63, 0, 9, 28, 18, 60, 63, 40,
  36, 54, 58, 30, 47, 37, 13, 1, 13, 30, 29, 21, 63, 46, 19, 41,
  37, 6, 30, 18, 54, 30, 36, 37, 42, 58, 48, 58, 8, 8, 64, 38,
  15, 64, 8, 1, 65, 56, 14, 55, 29, 25, 25, 59, 3]
theorem check3_72 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨72,by decide⟩) 46 := by
  have h := contribution hq ⟨72,by decide⟩ (by decide) factors72 (l := jet3_72)
    (r := 46) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_73 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43, 21, 26, 23, 24, 43, 63, 55, 10, 29, 17,
  53, 22, 31, 13, 23, 49, 16, 54, 27, 0, 6, 35, 48, 27, 18, 24,
  55, 14, 58, 64, 21, 27, 18, 22, 46, 21, 59, 28, 61, 29, 6, 51,
  29, 43, 58, 48, 46, 59, 21, 10, 17, 18, 47, 10, 35, 39, 53, 1,
  47, 41, 25, 22, 51, 43, 38, 55, 19, 51, 3, 37, 25]
theorem check3_73 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨73,by decide⟩) 58 := by
  have h := contribution hq ⟨73,by decide⟩ (by decide) factors73 (l := jet3_73)
    (r := 58) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_74 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 14, 59, 7, 16, 54, 42, 38, 56,
  27, 31, 1, 54, 35, 8, 24, 7, 4, 0, 25, 39, 23, 30, 15, 0,
  27, 57, 1, 11, 51, 15, 46, 10, 42, 34, 47, 29, 17, 45, 56, 14,
  4, 66, 1, 64, 17, 8, 63, 61, 22, 8, 28, 40, 63, 35, 10, 46,
  18, 41, 42, 35, 5, 11, 35, 57, 16, 50, 52, 37, 60]
theorem check3_74 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨74,by decide⟩) 22 := by
  have h := contribution hq ⟨74,by decide⟩ (by decide) factors74 (l := jet3_74)
    (r := 22) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_75 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 17, 57, 47, 38,
  11, 12, 13, 62, 57, 40, 8, 51, 37, 20, 21, 27, 44, 16, 37, 43,
  20, 60, 5, 57, 62, 0, 4, 7, 40, 60, 63, 45, 40, 55, 40, 55,
  48, 51, 47, 19, 17, 50, 33, 37, 32, 52, 54, 49, 1, 21, 37, 34,
  4, 4, 12, 21, 56, 10, 4, 61, 41, 53, 4, 20, 61]
theorem check3_75 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨75,by decide⟩) 0 := by
  have h := contribution hq ⟨75,by decide⟩ (by decide) factors75 (l := jet3_75)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

end FifteenBeta.IntervalSeed
