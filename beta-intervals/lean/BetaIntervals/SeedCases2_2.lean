module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData2

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_76 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 33, 63, 25, 61, 63, 60, 2, 57, 39, 28, 31, 29,
  53, 55, 36, 49, 16, 30, 37, 37, 1, 20, 64, 65, 31, 34, 29, 29,
  59, 4, 48, 8, 33, 52, 36, 26, 3, 16, 47, 9, 12, 35]
theorem check2_76 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨76,by decide⟩) 47 := by
  have h := contribution hq ⟨76,by decide⟩ (by decide) factors76 (l := jet2_76)
    (r := 47) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_77 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 60, 4, 4, 53, 63, 2, 31, 58, 10, 19,
  15, 31, 49, 24, 30, 40, 22, 30, 40, 48, 52, 52, 64, 23, 39, 57,
  1, 41, 46, 8, 32, 8, 60, 49, 2, 2, 10, 66, 18, 27]
theorem check2_77 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨77,by decide⟩) 1 := by
  have h := contribution hq ⟨77,by decide⟩ (by decide) factors77 (l := jet2_77)
    (r := 1) (by decide +kernel)
  simpa only [Int.cast_one] using h

def jet2_78 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 39, 55, 11, 25, 23, 8, 9, 38,
  59, 25, 20, 54, 44, 26, 1, 54, 58, 64, 42, 17, 47, 33, 26, 26,
  8, 62, 64, 45, 12, 16, 7, 35, 22, 25, 61, 46, 54, 5]
theorem check2_78 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨78,by decide⟩) 1 := by
  have h := contribution hq ⟨78,by decide⟩ (by decide) factors78 (l := jet2_78)
    (r := 1) (by decide +kernel)
  simpa only [Int.cast_one] using h

def jet2_79 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 42, 3, 50, 5, 31,
  27, 43, 48, 11, 45, 9, 42, 56, 21, 24, 55, 22, 1, 48, 52, 2,
  22, 21, 54, 54, 47, 3, 49, 8, 42, 20, 40, 59, 62, 9]
theorem check2_79 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨79,by decide⟩) 13 := by
  have h := contribution hq ⟨79,by decide⟩ (by decide) factors79 (l := jet2_79)
    (r := 13) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
