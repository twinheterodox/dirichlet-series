module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def prefix2 : List (Nat × Nat) := [
  (37,41), (41,46), (46,51), (51,57),
  (57,64), (64,72), (72,81), (81,91),
  (91,102), (102,114), (113,127), (127,142)]

set_option maxHeartbeats 5000000 in
theorem prefix2_pass : passes prefix2 = true := by decide +kernel

end UniformBeta.Numeric
