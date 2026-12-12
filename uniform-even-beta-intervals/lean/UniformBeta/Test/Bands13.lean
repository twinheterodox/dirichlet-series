module

public import UniformBeta.Numeric

@[expose] public section
namespace UniformBeta.Numeric

def bands13 : List (Nat × Nat) := [
  (1254,1410), (1267,1425), (1281,1441), (1295,1456),
  (1309,1472), (1323,1488), (1338,1505), (1353,1522),
  (1368,1539), (1382,1554), (1397,1571), (1412,1588)]

set_option maxHeartbeats 5000000 in
theorem bands13_pass : passes bands13 = true := by decide +kernel

end UniformBeta.Numeric
