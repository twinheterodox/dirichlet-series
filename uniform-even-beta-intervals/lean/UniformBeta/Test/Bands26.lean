module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands26 : List (Nat × Nat) := [
  (7222,8124), (7305,8218), (7390,8313), (7475,8409),
  (7561,8506), (7649,8605), (7738,8705), (7827,8805),
  (7917,8906), (8008,9009), (8101,9113), (8194,9218)]

set_option maxHeartbeats 5000000 in
theorem bands26_pass : passes bands26 = true := by decide +kernel

end UniformBeta.Numeric
