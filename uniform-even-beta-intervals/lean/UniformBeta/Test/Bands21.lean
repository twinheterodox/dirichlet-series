module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands21 : List (Nat × Nat) := [
  (3643,4098), (3684,4144), (3725,4190), (3767,4237),
  (3810,4286), (3854,4335), (3898,4385), (3943,4435),
  (3988,4486), (4034,4538), (4080,4590), (4127,4642)]

set_option maxHeartbeats 5000000 in
theorem bands21_pass : passes bands21 = true := by decide +kernel

end UniformBeta.Numeric
