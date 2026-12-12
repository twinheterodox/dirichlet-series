module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands4 : List (Nat × Nat) := [
  (412,463), (416,468), (420,472), (424,477),
  (428,481), (432,486), (437,491), (441,496),
  (446,501), (450,506), (455,511), (459,516)]

set_option maxHeartbeats 5000000 in
theorem bands4_pass : passes bands4 = true := by decide +kernel

end UniformBeta.Numeric
