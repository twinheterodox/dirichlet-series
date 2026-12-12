module

public import BetaIntervals.SeedEval
public import BetaIntervals.SeedData6

@[expose] public section
namespace FifteenBeta.IntervalSeed

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

def jet2_92 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 24, 40, 15, 63, 15, 15, 50, 20, 4, 11]
theorem check2_92 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨92,by decide⟩) 5 := by
  have h := contribution hq ⟨92,by decide⟩ (by decide) factors92 (l := jet2_92)
    (r := 5) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_93 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 56, 60, 14, 12, 10, 42, 11, 36]
theorem check2_93 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨93,by decide⟩) 49 := by
  have h := contribution hq ⟨93,by decide⟩ (by decide) factors93 (l := jet2_93)
    (r := 49) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_94 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 49, 1, 1, 28, 3, 16]
theorem check2_94 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨94,by decide⟩) 37 := by
  have h := contribution hq ⟨94,by decide⟩ (by decide) factors94 (l := jet2_94)
    (r := 37) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_95 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 46, 39, 1]
theorem check2_95 (hq : 0 < 2) :
    Near ((P:ℚ)^(24*2) * part hq ⟨95,by decide⟩) 25 := by
  have h := contribution hq ⟨95,by decide⟩ (by decide) factors95 (l := jet2_95)
    (r := 25) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end FifteenBeta.IntervalSeed
