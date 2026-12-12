module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands23 : List (Nat × Nat) := [
  (4784,5382), (4839,5443), (4894,5505), (4950,5568),
  (5007,5632), (5064,5697), (5123,5763), (5182,5829),
  (5241,5896), (5302,5964), (5363,6033), (5425,6103)]

set_option maxHeartbeats 5000000 in
theorem bands23_pass : passes bands23 = true := by decide +kernel

end UniformBeta.Numeric
