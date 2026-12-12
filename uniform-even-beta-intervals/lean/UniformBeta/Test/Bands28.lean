module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands28 : List (Nat × Nat) := [
  (9513,10702), (9623,10825), (9734,10950), (9846,11076),
  (9960,11205), (10076,11335), (10192,11466), (10310,11598),
  (10429,11732), (10550,11868), (10672,12006), (10796,12145)]

set_option maxHeartbeats 5000000 in
theorem bands28_pass : passes bands28 = true := by decide +kernel

end UniformBeta.Numeric
