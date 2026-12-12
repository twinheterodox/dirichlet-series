module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def prefix1 : List (Nat × Nat) := [
  (12,13), (13,14), (14,15), (15,16),
  (16,18), (18,20), (20,22), (22,24),
  (24,27), (27,30), (30,33), (33,37)]

set_option maxHeartbeats 5000000 in
theorem prefix1_pass : passes prefix1 = true := by decide +kernel

end UniformBeta.Numeric
