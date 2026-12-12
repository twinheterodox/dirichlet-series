module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def prefix3 : List (Nat × Nat) := [
  (141,158), (157,176), (175,196), (195,219),
  (218,245), (244,274), (272,306)]

set_option maxHeartbeats 5000000 in
theorem prefix3_pass : passes prefix3 = true := by decide +kernel

end UniformBeta.Numeric
