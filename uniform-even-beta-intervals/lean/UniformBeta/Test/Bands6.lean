module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands6 : List (Nat × Nat) := [
  (521,586), (527,592), (532,598), (537,604),
  (543,610), (548,616), (553,622), (559,628),
  (564,634), (570,641), (576,648), (582,654)]

set_option maxHeartbeats 5000000 in
theorem bands6_pass : passes bands6 = true := by decide +kernel

end UniformBeta.Numeric
