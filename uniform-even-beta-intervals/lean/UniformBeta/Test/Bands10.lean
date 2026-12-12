module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands10 : List (Nat × Nat) := [
  (856,963), (865,973), (874,983), (883,993),
  (892,1003), (901,1013), (910,1023), (919,1033),
  (928,1044), (937,1054), (947,1065), (957,1076)]

set_option maxHeartbeats 5000000 in
theorem bands10_pass : passes bands10 = true := by decide +kernel

end UniformBeta.Numeric
