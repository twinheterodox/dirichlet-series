module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands27 : List (Nat × Nat) := [
  (8289,9325), (8385,9433), (8482,9542), (8580,9652),
  (8679,9763), (8778,9875), (8880,9990), (8983,10105),
  (9086,10221), (9191,10339), (9297,10459), (9405,10580)]

set_option maxHeartbeats 5000000 in
theorem bands27_pass : passes bands27 = true := by decide +kernel

end UniformBeta.Numeric
