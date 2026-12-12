module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands22 : List (Nat × Nat) := [
  (4174,4695), (4222,4749), (4270,4803), (4319,4858),
  (4368,4914), (4418,4970), (4469,5027), (4520,5085),
  (4572,5143), (4624,5202), (4677,5261), (4730,5321)]

set_option maxHeartbeats 5000000 in
theorem bands22_pass : passes bands22 = true := by decide +kernel

end UniformBeta.Numeric
