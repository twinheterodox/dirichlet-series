module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def prefix0 : List (Nat × Nat) := [
  (1,1), (2,2), (3,3), (4,4),
  (5,5), (6,6), (7,7), (8,8),
  (8,9), (9,10), (10,11), (11,12)]

set_option maxHeartbeats 5000000 in
theorem prefix0_pass : passes prefix0 = true := by decide +kernel

end UniformBeta.Numeric
