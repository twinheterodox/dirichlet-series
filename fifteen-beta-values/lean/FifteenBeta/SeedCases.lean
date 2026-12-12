module

public import FifteenBeta.SeedEval
public import FifteenBeta.SeedData

@[expose] public section
namespace FifteenBeta.Seed

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def jet1_77 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 6, 42, 11, 28,
  37, 24, 12, 37, 28, 5, 1, 10, 53, 20, 10, 0, 26, 18, 57]
theorem check1_77 (hq : 0 < 1) :
    Near ((P:ℚ)^(30*1) * part hq ⟨77,by decide⟩) 0 := by
  have h := contribution hq ⟨77,by decide⟩ (by decide) factors77 (l := jet1_77)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_ofNat, Int.cast_zero] using h

def jet1_78 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 50, 10, 49,
  45, 18, 44, 9, 0, 51, 15, 42, 0, 29, 3, 11, 36, 0, 11]
theorem check1_78 (hq : 0 < 1) :
    Near ((P:ℚ)^(30*1) * part hq ⟨78,by decide⟩) 12 := by
  have h := contribution hq ⟨78,by decide⟩ (by decide) factors78 (l := jet1_78)
    (r := 12) (by decide +kernel)
  simpa only [Int.cast_ofNat, Int.cast_zero] using h

def jet1_79 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 23, 37,
  55, 5, 24, 51, 21, 41, 56, 51, 35, 48, 40, 49, 19, 22, 11]
theorem check1_79 (hq : 0 < 1) :
    Near ((P:ℚ)^(30*1) * part hq ⟨79,by decide⟩) 12 := by
  have h := contribution hq ⟨79,by decide⟩ (by decide) factors79 (l := jet1_79)
    (r := 12) (by decide +kernel)
  simpa only [Int.cast_ofNat, Int.cast_zero] using h

def jet1_80 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 54,
  56, 20, 37, 20, 17, 6, 17, 12, 13, 43, 55, 30, 60, 35, 57]
theorem check1_80 (hq : 0 < 1) :
    Near ((P:ℚ)^(30*1) * part hq ⟨80,by decide⟩) 0 := by
  have h := contribution hq ⟨80,by decide⟩ (by decide) factors80 (l := jet1_80)
    (r := 0) (by decide +kernel)
  simpa only [Int.cast_ofNat, Int.cast_zero] using h

end FifteenBeta.Seed
