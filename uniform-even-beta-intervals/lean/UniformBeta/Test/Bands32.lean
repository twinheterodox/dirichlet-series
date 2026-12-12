module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands32 : List (Nat × Nat) := [
  (16531,18597), (16723,18813), (16917,19031), (17113,19252),
  (17312,19476), (17513,19702), (17717,19931), (17922,20162)]

set_option maxHeartbeats 5000000 in
theorem bands32_pass : passes bands32 = true := by decide +kernel

end UniformBeta.Numeric
