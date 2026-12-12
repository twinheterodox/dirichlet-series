module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands5 : List (Nat × Nat) := [
  (464,522), (468,526), (473,532), (478,537),
  (482,542), (487,547), (491,552), (496,558),
  (501,563), (506,569), (511,574), (516,580)]

set_option maxHeartbeats 5000000 in
theorem bands5_pass : passes bands5 = true := by decide +kernel

end UniformBeta.Numeric
