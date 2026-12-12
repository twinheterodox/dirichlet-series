module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands20 : List (Nat × Nat) := [
  (3182,3579), (3218,3620), (3255,3661), (3292,3703),
  (3329,3745), (3367,3787), (3404,3829), (3443,3873),
  (3481,3916), (3521,3961), (3561,4006), (3602,4052)]

set_option maxHeartbeats 5000000 in
theorem bands20_pass : passes bands20 = true := by decide +kernel

end UniformBeta.Numeric
