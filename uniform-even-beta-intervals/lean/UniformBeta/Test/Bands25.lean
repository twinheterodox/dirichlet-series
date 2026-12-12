module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands25 : List (Nat × Nat) := [
  (6294,7080), (6366,7161), (6439,7243), (6513,7327),
  (6588,7411), (6664,7497), (6741,7583), (6819,7671),
  (6898,7760), (6978,7850), (7059,7941), (7140,8032)]

set_option maxHeartbeats 5000000 in
theorem bands25_pass : passes bands25 = true := by decide +kernel

end UniformBeta.Numeric
