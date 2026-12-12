module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData3

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_80 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 2, 32, 39,
  15, 30, 37, 46, 54, 14, 24, 52, 59, 41, 16, 6, 27, 2, 49, 49,
  1, 46, 39, 34, 29, 42, 15, 15, 32, 6, 11, 46, 66, 60]
theorem check2_80 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨80,by decide⟩) 63 := by
  have h := contribution hq ⟨80,by decide⟩ (by decide) factors80 (l := jet2_80)
    (r := 63) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_81 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 48,
  19, 0, 66, 40, 16, 51, 27, 1, 17, 13, 57, 64, 37, 56, 20, 40,
  64, 16, 17, 58, 30, 24, 7, 45, 47, 6, 19, 19, 17, 7]
theorem check2_81 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨81,by decide⟩) 6 := by
  have h := contribution hq ⟨81,by decide⟩ (by decide) factors81 (l := jet2_81)
    (r := 6) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_82 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  37, 49, 11, 49, 46, 27, 53, 59, 19, 38, 4, 48, 11, 15, 55, 15,
  23, 46, 6, 32, 18, 58, 61, 19, 39, 12, 14, 46, 64, 7]
theorem check2_82 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨82,by decide⟩) 6 := by
  have h := contribution hq ⟨82,by decide⟩ (by decide) factors82 (l := jet2_82)
    (r := 6) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_83 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 26, 55, 1, 33, 61, 26, 24, 49, 31, 45, 55, 39, 28, 22,
  12, 27, 13, 1, 16, 7, 41, 37, 42, 4, 20, 22, 54, 60]
theorem check2_83 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨83,by decide⟩) 63 := by
  have h := contribution hq ⟨83,by decide⟩ (by decide) factors83 (l := jet2_83)
    (r := 63) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
