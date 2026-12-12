module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands30 : List (Nat × Nat) := [
  (12536,14103), (12682,14267), (12829,14432), (12977,14599),
  (13128,14769), (13281,14941), (13435,15114), (13591,15289),
  (13748,15466), (13907,15645), (14068,15826), (14231,16009)]

set_option maxHeartbeats 5000000 in
theorem bands30_pass : passes bands30 = true := by decide +kernel

end UniformBeta.Numeric
