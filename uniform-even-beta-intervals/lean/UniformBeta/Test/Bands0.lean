module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands0 : List (Nat × Nat) := [
  (269,302), (271,304), (273,307), (276,310),
  (278,312), (280,315), (283,318), (286,321),
  (288,324), (291,327), (294,330), (296,333)]

set_option maxHeartbeats 5000000 in
theorem bands0_pass : passes bands0 = true := by decide +kernel

end UniformBeta.Numeric
