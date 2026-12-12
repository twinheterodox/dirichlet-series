module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands3 : List (Nat × Nat) := [
  (367,412), (370,416), (374,420), (377,424),
  (381,428), (384,432), (388,436), (392,441),
  (396,445), (400,450), (404,454), (408,459)]

set_option maxHeartbeats 5000000 in
theorem bands3_pass : passes bands3 = true := by decide +kernel

end UniformBeta.Numeric
