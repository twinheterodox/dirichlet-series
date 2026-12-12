module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands15 : List (Nat × Nat) := [
  (1630,1833), (1648,1854), (1667,1875), (1685,1895),
  (1704,1917), (1723,1938), (1741,1958), (1760,1980),
  (1780,2002), (1800,2025), (1821,2048), (1839,2068)]

set_option maxHeartbeats 5000000 in
theorem bands15_pass : passes bands15 = true := by decide +kernel

end UniformBeta.Numeric
