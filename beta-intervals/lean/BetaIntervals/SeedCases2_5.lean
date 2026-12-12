module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData5

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_88 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 11, 23, 48,
  28, 22, 37, 10, 5, 4, 18, 50, 10, 57, 7, 27, 4, 64]
theorem check2_88 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨88,by decide⟩) 55 := by
  have h := contribution hq ⟨88,by decide⟩ (by decide) factors88 (l := jet2_88)
    (r := 55) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_89 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 16,
  41, 13, 39, 8, 30, 23, 13, 22, 60, 63, 43, 49, 18, 9]
theorem check2_89 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨89,by decide⟩) 53 := by
  have h := contribution hq ⟨89,by decide⟩ (by decide) factors89 (l := jet2_89)
    (r := 53) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_90 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  35, 33, 61, 26, 31, 57, 12, 20, 7, 16, 57, 20, 59, 6]
theorem check2_90 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨90,by decide⟩) 49 := by
  have h := contribution hq ⟨90,by decide⟩ (by decide) factors90 (l := jet2_90)
    (r := 49) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_91 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 62, 19, 57, 27, 49, 3, 1, 62, 44, 31, 31, 18]
theorem check2_91 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨91,by decide⟩) 45 := by
  have h := contribution hq ⟨91,by decide⟩ (by decide) factors91 (l := jet2_91)
    (r := 45) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
