module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands18 : List (Nat × Nat) := [
  (2428,2731), (2455,2761), (2482,2792), (2510,2823),
  (2538,2855), (2567,2887), (2596,2920), (2625,2953),
  (2655,2986), (2685,3020), (2715,3054), (2746,3089)]

set_option maxHeartbeats 5000000 in
theorem bands18_pass : passes bands18 = true := by decide +kernel

end UniformBeta.Numeric
