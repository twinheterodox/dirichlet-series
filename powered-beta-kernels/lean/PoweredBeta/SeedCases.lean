module

public import PoweredBeta.SeedEval
public import PoweredBeta.SeedData

@[expose] public section
namespace PoweredBeta.Seed

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def jet1_371 : List ℤ := [
  0, 0, 0, 0, 0, 202, 64, 141, 161, 195, 8, 214, 75, 45, 123, 109,
  15, 149, 21, 5, 124, 231, 237, 166, 175, 176, 268, 59, 186, 3, 175, 107,
  188, 0, 267]
theorem check1_371 (hq : 0 < 1) :
    Near ((P:ℚ)^(46*1) * part hq ⟨371,by decide⟩) 207 := by
  have h := contribution hq ⟨371,by decide⟩ (by decide) factors371 (l := jet1_371)
    (r := 207) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet1_372 : List ℤ := [
  0, 0, 0, 0, 0, 234, 186, 166, 56, 138, 225, 168, 260, 156, 265, 73,
  52, 122, 19, 107, 125, 209, 176, 163, 248, 108, 140, 79, 53, 118, 248, 84,
  42, 0, 11]
theorem check1_372 (hq : 0 < 1) :
    Near ((P:ℚ)^(46*1) * part hq ⟨372,by decide⟩) 197 := by
  have h := contribution hq ⟨372,by decide⟩ (by decide) factors372 (l := jet1_372)
    (r := 197) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet1_377 : List ℤ := [
  0, 0, 0, 0, 0, 0, 152, 252, 43, 128, 264, 154, 262, 1, 57, 165,
  46, 266, 72, 161, 27, 220, 140, 251, 44, 167, 164, 12, 101, 24, 222, 256,
  86, 22, 11]
theorem check1_377 (hq : 0 < 1) :
    Near ((P:ℚ)^(46*1) * part hq ⟨377,by decide⟩) 197 := by
  have h := contribution hq ⟨377,by decide⟩ (by decide) factors377 (l := jet1_377)
    (r := 197) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet1_378 : List ℤ := [
  0, 0, 0, 0, 0, 0, 168, 52, 90, 99, 221, 241, 148, 171, 63, 239,
  65, 25, 207, 93, 44, 229, 268, 150, 261, 43, 68, 169, 55, 69, 33, 198,
  180, 265, 267]
theorem check1_378 (hq : 0 < 1) :
    Near ((P:ℚ)^(46*1) * part hq ⟨378,by decide⟩) 207 := by
  have h := contribution hq ⟨378,by decide⟩ (by decide) factors378 (l := jet1_378)
    (r := 207) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_371 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185, 32, 266, 240, 102, 157,
  266, 74, 147, 142, 183, 180, 98, 262, 138, 2, 207, 254, 86, 14, 0, 75,
  9, 62, 34, 200, 92, 100, 20, 21, 129, 63, 252, 156, 39, 105, 262, 100,
  260, 243, 122, 111, 239, 134, 139, 58, 268, 9, 205, 176, 120, 23, 210, 14,
  72, 179, 98, 98, 14, 239]
theorem check2_371 (hq : 0 < 2) :
    Near ((P:ℚ)^(46*2) * part hq ⟨371,by decide⟩) 53 := by
  have h := contribution hq ⟨371,by decide⟩ (by decide) factors371 (l := jet2_371)
    (r := 53) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_372 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 149, 161, 111, 266, 261, 109,
  111, 221, 210, 126, 223, 65, 140, 259, 5, 195, 142, 17, 46, 20, 0, 184,
  205, 127, 87, 132, 93, 66, 67, 30, 69, 90, 91, 146, 171, 150, 259, 66,
  64, 155, 59, 197, 34, 153, 237, 6, 37, 205, 216, 213, 133, 225, 31, 20,
  26, 102, 140, 140, 20, 34]
theorem check2_372 (hq : 0 < 2) :
    Near ((P:ℚ)^(46*2) * part hq ⟨372,by decide⟩) 78 := by
  have h := contribution hq ⟨372,by decide⟩ (by decide) factors372 (l := jet2_372)
    (r := 78) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_377 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 239, 212, 180, 59,
  12, 159, 251, 132, 189, 53, 196, 199, 185, 200, 155, 221, 16, 234, 107, 188,
  94, 93, 188, 62, 104, 256, 186, 4, 176, 48, 223, 99, 66, 145, 104, 38,
  144, 151, 131, 132, 114, 63, 43, 200, 114, 200, 248, 182, 174, 249, 37, 31,
  164, 94, 194, 196, 48, 34]
theorem check2_377 (hq : 0 < 2) :
    Near ((P:ℚ)^(46*2) * part hq ⟨377,by decide⟩) 78 := by
  have h := contribution hq ⟨377,by decide⟩ (by decide) factors377 (l := jet2_377)
    (r := 78) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet2_378 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248, 256, 126, 122,
  116, 192, 95, 200, 213, 64, 191, 220, 264, 140, 243, 74, 65, 110, 48, 24,
  12, 92, 24, 151, 19, 233, 184, 218, 177, 195, 183, 150, 100, 236, 19, 188,
  47, 25, 11, 200, 26, 71, 57, 140, 26, 140, 66, 235, 68, 255, 268, 210,
  61, 12, 82, 191, 195, 239]
theorem check2_378 (hq : 0 < 2) :
    Near ((P:ℚ)^(46*2) * part hq ⟨378,by decide⟩) 53 := by
  have h := contribution hq ⟨378,by decide⟩ (by decide) factors378 (l := jet2_378)
    (r := 53) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_371 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248,
  12, 89, 2, 103, 233, 43, 33, 255, 129, 52, 19, 86, 116, 214, 23, 106,
  256, 222, 22, 192, 127, 96, 19, 241, 148, 193, 80, 43, 115, 109, 111, 41,
  182, 219, 262, 223, 136, 55, 22, 107, 191, 234, 203, 75, 237, 251, 192, 212,
  65, 185, 235, 131, 192, 45, 24, 202, 117, 117, 45, 159, 112, 173, 211, 113,
  61, 37, 250, 49, 84, 135, 138, 241, 73, 64, 42, 88, 79, 67, 50, 256,
  22, 202, 184, 268, 134, 0, 241, 210, 219]
theorem check3_371 (hq : 0 < 3) :
    Near ((P:ℚ)^(46*3) * part hq ⟨371,by decide⟩) 55 := by
  have h := contribution hq ⟨371,by decide⟩ (by decide) factors371 (l := jet3_371)
    (r := 55) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_372 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 165,
  21, 223, 138, 113, 206, 8, 125, 110, 24, 91, 235, 16, 203, 240, 242, 51,
  179, 254, 173, 67, 155, 168, 235, 220, 259, 136, 140, 8, 134, 258, 127, 139,
  184, 47, 55, 54, 238, 29, 173, 120, 267, 6, 19, 64, 213, 103, 67, 102,
  181, 122, 75, 162, 67, 146, 42, 219, 3, 3, 146, 211, 196, 101, 33, 265,
  174, 132, 34, 153, 147, 169, 107, 220, 195, 112, 208, 154, 71, 50, 222, 179,
  173, 219, 53, 200, 100, 0, 220, 233, 47]
theorem check3_372 (hq : 0 < 3) :
    Near ((P:ℚ)^(46*3) * part hq ⟨372,by decide⟩) 240 := by
  have h := contribution hq ⟨372,by decide⟩ (by decide) factors372 (l := jet3_372)
    (r := 240) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_377 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 13, 185, 139, 155, 70, 14, 155, 47, 144, 29, 199, 30, 200, 8,
  172, 45, 34, 50, 57, 266, 186, 0, 209, 72, 260, 128, 258, 37, 146, 5,
  173, 90, 123, 82, 137, 18, 264, 0, 36, 99, 241, 23, 168, 128, 229, 141,
  211, 231, 25, 137, 234, 242, 218, 200, 14, 162, 62, 141, 84, 77, 111, 162,
  224, 157, 21, 189, 170, 78, 263, 238, 182, 114, 104, 237, 76, 125, 40, 135,
  81, 132, 199, 188, 21, 245, 14, 130, 47]
theorem check3_377 (hq : 0 < 3) :
    Near ((P:ℚ)^(46*3) * part hq ⟨377,by decide⟩) 240 := by
  have h := contribution hq ⟨377,by decide⟩ (by decide) factors377 (l := jet3_377)
    (r := 240) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

def jet3_378 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 238, 221, 41, 127, 40, 8, 127, 219, 236, 55, 229, 94, 268, 43,
  252, 141, 250, 67, 71, 152, 260, 0, 81, 118, 187, 150, 109, 98, 45, 195,
  22, 13, 224, 239, 232, 164, 74, 0, 59, 95, 253, 90, 96, 150, 54, 119,
  159, 132, 168, 232, 249, 23, 163, 268, 8, 131, 266, 119, 48, 44, 25, 131,
  128, 205, 12, 108, 174, 83, 35, 136, 104, 142, 21, 97, 5, 33, 215, 154,
  200, 37, 229, 69, 12, 140, 8, 228, 219]
theorem check3_378 (hq : 0 < 3) :
    Near ((P:ℚ)^(46*3) * part hq ⟨378,by decide⟩) 55 := by
  have h := contribution hq ⟨378,by decide⟩ (by decide) factors378 (l := jet3_378)
    (r := 55) (by decide +kernel)
  simpa only [Int.cast_ofNat] using h

end PoweredBeta.Seed
