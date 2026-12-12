module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands14 : List (Nat × Nat) := [
  (1428,1606), (1444,1624), (1460,1642), (1476,1660),
  (1492,1678), (1508,1696), (1525,1715), (1542,1734),
  (1559,1753), (1576,1773), (1594,1793), (1612,1813)]

set_option maxHeartbeats 5000000 in
theorem bands14_pass : passes bands14 = true := by decide +kernel

end UniformBeta.Numeric
