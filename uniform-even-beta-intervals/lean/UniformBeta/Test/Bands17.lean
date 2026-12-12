module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands17 : List (Nat × Nat) := [
  (2124,2389), (2148,2416), (2172,2443), (2196,2470),
  (2221,2498), (2246,2526), (2271,2554), (2296,2583),
  (2322,2612), (2348,2641), (2374,2670), (2401,2701)]

set_option maxHeartbeats 5000000 in
theorem bands17_pass : passes bands17 = true := by decide +kernel

end UniformBeta.Numeric
