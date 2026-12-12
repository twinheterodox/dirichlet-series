module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands16 : List (Nat × Nat) := [
  (1859,2091), (1880,2115), (1901,2138), (1922,2162),
  (1944,2187), (1966,2211), (1988,2236), (2009,2260),
  (2032,2286), (2055,2311), (2078,2337), (2101,2363)]

set_option maxHeartbeats 5000000 in
theorem bands16_pass : passes bands16 = true := by decide +kernel

end UniformBeta.Numeric
