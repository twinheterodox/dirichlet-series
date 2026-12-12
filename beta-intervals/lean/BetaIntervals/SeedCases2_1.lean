module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData1

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_72 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 37, 60, 19,
  25, 56, 5, 54, 62, 30, 14, 14, 60, 66, 45, 55, 64, 42, 50, 14,
  16, 2, 9, 4, 26, 36, 42, 34, 60, 42, 55, 52, 64, 59, 47, 57,
  45, 1, 5, 64, 18, 49, 1, 48, 38, 18, 48, 46, 5, 18]
theorem check2_72 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨72,by decide⟩) 45 := by
  have h := contribution hq ⟨72,by decide⟩ (by decide) factors72 (l := jet2_72)
    (r := 45) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_73 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 52,
  60, 1, 63, 55, 58, 29, 46, 34, 8, 52, 7, 7, 40, 10, 39, 60,
  20, 24, 12, 47, 61, 14, 46, 10, 22, 13, 65, 35, 24, 26, 59, 56,
  50, 32, 4, 50, 51, 44, 15, 37, 37, 57, 6, 9, 20, 6]
theorem check2_73 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨73,by decide⟩) 49 := by
  have h := contribution hq ⟨73,by decide⟩ (by decide) factors73 (l := jet2_73)
    (r := 49) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_74 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  35, 9, 54, 1, 23, 12, 61, 10, 22, 36, 60, 25, 40, 47, 17, 17,
  10, 26, 47, 62, 61, 22, 60, 14, 43, 1, 63, 6, 8, 56, 42, 15,
  42, 27, 25, 19, 61, 48, 24, 57, 10, 61, 40, 13, 0, 9]
theorem check2_74 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨74,by decide⟩) 53 := by
  have h := contribution hq ⟨74,by decide⟩ (by decide) factors74 (l := jet2_74)
    (r := 53) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_75 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 28, 37, 55, 1, 36, 3, 43, 6, 41, 32, 27, 14, 60,
  46, 54, 58, 58, 46, 7, 13, 42, 48, 19, 10, 47, 45, 66, 37, 47,
  66, 44, 39, 33, 62, 43, 45, 45, 14, 4, 16, 66, 57, 64]
theorem check2_75 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨75,by decide⟩) 55 := by
  have h := contribution hq ⟨75,by decide⟩ (by decide) factors75 (l := jet2_75)
    (r := 55) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
