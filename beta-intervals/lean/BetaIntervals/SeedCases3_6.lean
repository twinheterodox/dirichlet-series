module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData6

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet3_92 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 29,
  9, 48, 29, 32, 47, 47, 33, 32, 17, 42, 14, 56, 49]
theorem check3_92 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨92,by decide⟩) 32 := by
  have h := contribution hq ⟨92,by decide⟩ (by decide) factors92 (l := jet3_92)
    (r := 32) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_93 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 64, 55, 16, 54, 60, 49, 41, 38, 12, 34, 36, 33]
theorem check3_93 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨93,by decide⟩) 63 := by
  have h := contribution hq ⟨93,by decide⟩ (by decide) factors93 (l := jet3_93)
    (r := 63) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_94 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 59, 23, 5, 16, 24, 52, 15, 32, 25]
theorem check3_94 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨94,by decide⟩) 54 := by
  have h := contribution hq ⟨94,by decide⟩ (by decide) factors94 (l := jet3_94)
    (r := 54) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_95 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 66, 60, 16, 6, 41, 32]
theorem check3_95 (hq : 0 < 3) :
    Near ((P:ℚ)^(24*3) * part hq ⟨95,by decide⟩) 33 := by
  have h := contribution hq ⟨95,by decide⟩ (by decide) factors95 (l := jet3_95)
    (r := 33) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
