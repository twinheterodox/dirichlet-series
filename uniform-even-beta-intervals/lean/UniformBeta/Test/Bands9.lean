module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands9 : List (Nat × Nat) := [
  (754,848), (762,857), (770,866), (778,875),
  (786,884), (794,893), (803,903), (812,913),
  (821,923), (830,933), (839,943), (847,952)]

set_option maxHeartbeats 5000000 in
theorem bands9_pass : passes bands9 = true := by decide +kernel

end UniformBeta.Numeric
