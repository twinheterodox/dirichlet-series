module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData5

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_88 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 42, 54, 54, 14, 55, 10, 18, 0, 4, 44, 25, 50, 35, 40,
  65, 46, 37, 5, 31, 33, 38, 40, 49, 18, 34, 35, 61]
theorem check3_88 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨88,by decide⟩) 0 := by
  have h := contribution hq ⟨88,by decide⟩ (by decide) factors88 (l := jet3_88)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_89 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 9, 49, 52, 37, 38, 2, 44, 19, 66, 59, 24,
  49, 62, 8, 37, 36, 28, 53, 17, 37, 30, 10, 16, 60]
theorem check3_89 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨89,by decide⟩) 22 := by
  have h := contribution hq ⟨89,by decide⟩ (by decide) factors89 (l := jet3_89)
    (r := 22) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_90 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 53, 7, 22, 28, 11, 64, 47, 12,
  50, 35, 35, 27, 5, 62, 36, 61, 38, 58, 22, 13, 25]
theorem check3_90 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨90,by decide⟩) 58 := by
  have h := contribution hq ⟨90,by decide⟩ (by decide) factors90 (l := jet3_90)
    (r := 58) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_91 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 43, 65, 19,
  42, 48, 8, 16, 50, 23, 65, 28, 63, 44, 2, 14, 3]
theorem check3_91 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨91,by decide⟩) 46 := by
  have h := contribution hq ⟨91,by decide⟩ (by decide) factors91 (l := jet3_91)
    (r := 46) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
