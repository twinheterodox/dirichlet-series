module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands29 : List (Nat × Nat) := [
  (10920,12285), (11047,12427), (11175,12571), (11304,12717),
  (11435,12864), (11567,13012), (11701,13163), (11836,13315),
  (11973,13469), (12111,13624), (12251,13782), (12393,13942)]

set_option maxHeartbeats 5000000 in
theorem bands29_pass : passes bands29 = true := by decide +kernel

end UniformBeta.Numeric
