module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands7 : List (Nat × Nat) := [
  (588,661), (594,668), (600,675), (607,682),
  (613,689), (619,696), (625,703), (632,711),
  (639,718), (645,725), (651,732), (658,740)]

set_option maxHeartbeats 5000000 in
theorem bands7_pass : passes bands7 = true := by decide +kernel

end UniformBeta.Numeric
