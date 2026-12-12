module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands19 : List (Nat × Nat) := [
  (2777,3124), (2809,3160), (2841,3196), (2874,3233),
  (2907,3270), (2940,3307), (2973,3344), (3007,3382),
  (3041,3421), (3076,3460), (3111,3499), (3146,3539)]

set_option maxHeartbeats 5000000 in
theorem bands19_pass : passes bands19 = true := by decide +kernel

end UniformBeta.Numeric
