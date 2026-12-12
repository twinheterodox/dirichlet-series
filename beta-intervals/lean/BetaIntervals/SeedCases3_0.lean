module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData0

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_68 : List ℤ := [
  0, 0, 0, 0, 0, 0, 5, 0, 40, 10, 25, 4, 57, 29, 11, 60,
  51, 35, 54, 24, 47, 40, 16, 16, 48, 5, 51, 30, 44, 8, 17, 44,
  20, 54, 6, 66, 60, 13, 46, 29, 14, 40, 23, 64, 11, 57, 64, 29,
  17, 8, 22, 53, 18, 51, 51, 49, 32, 6, 5, 28, 22, 60, 42, 29,
  63, 28, 53, 7, 62, 46, 21, 61, 14, 32, 6, 57, 37, 42, 65, 6,
  8, 4, 47, 20, 57, 29, 18, 61, 13, 52, 37, 23, 32]
theorem check3_68 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨68,by decide⟩) 33 := by
  have h := contribution hq ⟨68,by decide⟩ (by decide) factors68 (l := jet3_68)
    (r := 33) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_69 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 47, 52, 20, 0, 59, 6,
  27, 28, 30, 17, 36, 35, 39, 51, 65, 41, 63, 36, 46, 6, 33, 6,
  53, 31, 13, 64, 55, 62, 1, 28, 59, 65, 52, 30, 61, 3, 4, 63,
  32, 26, 60, 18, 3, 18, 42, 27, 26, 22, 23, 42, 66, 4, 49, 48,
  60, 57, 25, 52, 28, 63, 39, 56, 60, 22, 11, 26, 4, 64, 28, 41,
  37, 28, 62, 19, 53, 37, 29, 63, 14, 55, 54, 18, 25]
theorem check3_69 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨69,by decide⟩) 54 := by
  have h := contribution hq ⟨69,by decide⟩ (by decide) factors69 (l := jet3_69)
    (r := 54) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_70 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 5, 50, 55,
  54, 47, 11, 60, 59, 16, 27, 23, 37, 20, 49, 55, 18, 51, 57, 27,
  62, 59, 53, 28, 56, 1, 22, 24, 37, 15, 11, 36, 6, 2, 16, 24,
  49, 57, 2, 21, 59, 32, 46, 52, 62, 21, 30, 17, 28, 5, 42, 21,
  42, 38, 64, 15, 14, 23, 11, 31, 50, 65, 15, 6, 45, 30, 59, 46,
  54, 42, 65, 43, 51, 53, 61, 18, 0, 24, 22, 30, 33]
theorem check3_70 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨70,by decide⟩) 63 := by
  have h := contribution hq ⟨70,by decide⟩ (by decide) factors70 (l := jet3_70)
    (r := 63) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_71 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22,
  32, 55, 0, 29, 46, 35, 18, 55, 35, 55, 20, 41, 41, 0, 22, 63,
  41, 19, 22, 50, 34, 9, 59, 48, 27, 46, 60, 23, 9, 25, 8, 25,
  56, 53, 4, 7, 58, 45, 19, 17, 49, 2, 30, 59, 52, 65, 34, 40,
  50, 4, 43, 56, 48, 41, 63, 10, 47, 0, 0, 21, 52, 9, 58, 61,
  18, 37, 22, 57, 20, 44, 11, 16, 14, 30, 53, 42, 49]
theorem check3_71 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨71,by decide⟩) 32 := by
  have h := contribution hq ⟨71,by decide⟩ (by decide) factors71 (l := jet3_71)
    (r := 32) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
