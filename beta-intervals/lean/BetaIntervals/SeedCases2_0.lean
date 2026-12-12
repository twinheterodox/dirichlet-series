module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData0

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_68 : List ℤ := [
  0, 0, 0, 0, 33, 0, 42, 44, 54, 3, 63, 45, 55, 56, 55, 9,
  48, 0, 60, 62, 60, 14, 3, 53, 21, 5, 9, 47, 44, 51, 38, 6,
  28, 0, 34, 23, 10, 36, 58, 53, 28, 20, 46, 35, 26, 38, 60, 11,
  8, 2, 44, 59, 19, 30, 8, 48, 35, 42, 55, 28, 30, 1]
theorem check2_68 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨68,by decide⟩) 25 := by
  have h := contribution hq ⟨68,by decide⟩ (by decide) factors68 (l := jet2_68)
    (r := 25) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_69 : List ℤ := [
  0, 0, 0, 0, 0, 0, 25, 25, 46, 34, 36, 45, 35, 35, 40, 62,
  49, 19, 2, 14, 62, 7, 40, 25, 66, 6, 45, 28, 19, 7, 30, 41,
  43, 51, 64, 1, 27, 66, 45, 4, 24, 53, 54, 29, 27, 62, 45, 39,
  26, 19, 48, 27, 26, 34, 49, 48, 21, 21, 58, 13, 29, 16]
theorem check2_69 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨69,by decide⟩) 37 := by
  have h := contribution hq ⟨69,by decide⟩ (by decide) factors69 (l := jet2_69)
    (r := 37) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_70 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 64, 61, 10, 57, 14, 58, 57, 45,
  36, 22, 50, 65, 0, 35, 49, 24, 17, 8, 30, 38, 5, 31, 0, 43,
  26, 11, 65, 30, 59, 42, 22, 21, 57, 64, 6, 56, 44, 56, 23, 23,
  42, 51, 28, 19, 25, 15, 13, 38, 55, 25, 63, 8, 61, 36]
theorem check2_70 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨70,by decide⟩) 49 := by
  have h := contribution hq ⟨70,by decide⟩ (by decide) factors70 (l := jet2_70)
    (r := 49) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_71 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 53, 66, 13, 22, 55,
  60, 66, 40, 54, 25, 27, 4, 61, 32, 15, 26, 44, 6, 2, 12, 56,
  53, 24, 27, 53, 45, 17, 51, 6, 7, 27, 19, 2, 1, 2, 46, 47,
  8, 19, 60, 62, 31, 19, 52, 65, 35, 9, 43, 48, 18, 11]
theorem check2_71 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨71,by decide⟩) 5 := by
  have h := contribution hq ⟨71,by decide⟩ (by decide) factors71 (l := jet2_71)
    (r := 5) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
