module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData2

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_76 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 7,
  54, 29, 22, 53, 34, 31, 14, 25, 31, 58, 35, 40, 62, 4, 23, 62,
  16, 41, 22, 42, 56, 27, 10, 30, 66, 25, 46, 0, 40, 18, 61, 58,
  51, 24, 46, 19, 7, 48, 7, 15, 59, 24, 4, 34, 52, 36, 64, 33,
  18, 29, 38, 35, 0, 38, 65, 34, 51, 65, 17, 58, 66]
theorem check3_76 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨76,by decide⟩) 0 := by
  have h := contribution hq ⟨76,by decide⟩ (by decide) factors76 (l := jet3_76)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_77 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 40, 4, 13, 24, 35, 56, 40, 34, 50, 22, 3, 16, 46, 64, 3,
  14, 27, 62, 47, 26, 3, 15, 11, 66, 21, 3, 5, 34, 23, 18, 29,
  48, 0, 48, 5, 14, 7, 58, 61, 25, 10, 43, 32, 26, 47, 51, 64,
  52, 52, 51, 34, 5, 11, 5, 25, 41, 51, 3, 24, 31]
theorem check3_77 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨77,by decide⟩) 0 := by
  have h := contribution hq ⟨77,by decide⟩ (by decide) factors77 (l := jet3_77)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_78 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 52, 43, 29, 59, 59, 52, 1, 66, 19, 63, 12, 9,
  37, 43, 20, 39, 22, 50, 29, 66, 7, 26, 63, 26, 29, 14, 9, 19,
  40, 15, 51, 2, 42, 8, 4, 0, 54, 43, 43, 38, 18, 38, 53, 10,
  21, 45, 29, 18, 50, 46, 21, 60, 34, 57, 33, 4, 53]
theorem check3_78 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨78,by decide⟩) 0 := by
  have h := contribution hq ⟨78,by decide⟩ (by decide) factors78 (l := jet3_78)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

def jet3_79 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 16, 26, 34, 15, 20, 63, 33, 11,
  49, 5, 39, 25, 12, 42, 51, 22, 57, 21, 52, 6, 16, 0, 7, 0,
  2, 54, 2, 5, 60, 16, 1, 2, 6, 42, 42, 65, 66, 0, 13, 61,
  44, 23, 49, 14, 20, 55, 2, 38, 18, 18, 23, 60, 10]
theorem check3_79 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨79,by decide⟩) 0 := by
  have h := contribution hq ⟨79,by decide⟩ (by decide) factors79 (l := jet3_79)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_zero] using h

end FifteenBeta.IntervalSeed
