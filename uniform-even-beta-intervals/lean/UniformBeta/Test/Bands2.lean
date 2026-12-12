module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands2 : List (Nat × Nat) := [
  (330,371), (333,374), (336,378), (339,381),
  (342,384), (345,388), (348,391), (351,394),
  (354,398), (357,401), (360,405), (364,409)]

set_option maxHeartbeats 5000000 in
theorem bands2_pass : passes bands2 = true := by decide +kernel

end UniformBeta.Numeric
