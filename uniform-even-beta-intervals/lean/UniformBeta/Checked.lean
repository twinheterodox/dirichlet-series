module

public import UniformBeta.Tables
public import UniformBeta.Test.Prefix0
public import UniformBeta.Test.Prefix1
public import UniformBeta.Test.Prefix2
public import UniformBeta.Test.Prefix3
public import UniformBeta.Test.Bands0
public import UniformBeta.Test.Bands1
public import UniformBeta.Test.Bands2
public import UniformBeta.Test.Bands3
public import UniformBeta.Test.Bands4
public import UniformBeta.Test.Bands5
public import UniformBeta.Test.Bands6
public import UniformBeta.Test.Bands7
public import UniformBeta.Test.Bands8
public import UniformBeta.Test.Bands9
public import UniformBeta.Test.Bands10
public import UniformBeta.Test.Bands11
public import UniformBeta.Test.Bands12
public import UniformBeta.Test.Bands13
public import UniformBeta.Test.Bands14
public import UniformBeta.Test.Bands15
public import UniformBeta.Test.Bands16
public import UniformBeta.Test.Bands17
public import UniformBeta.Test.Bands18
public import UniformBeta.Test.Bands19
public import UniformBeta.Test.Bands20
public import UniformBeta.Test.Bands21
public import UniformBeta.Test.Bands22
public import UniformBeta.Test.Bands23
public import UniformBeta.Test.Bands24
public import UniformBeta.Test.Bands25
public import UniformBeta.Test.Bands26
public import UniformBeta.Test.Bands27
public import UniformBeta.Test.Bands28
public import UniformBeta.Test.Bands29
public import UniformBeta.Test.Bands30
public import UniformBeta.Test.Bands31
public import UniformBeta.Test.Bands32

@[expose] public section
namespace UniformBeta.Numeric

theorem join {a b : List (Nat × Nat)} (h : passes a = true) (k : passes b = true) :
    passes (a ++ b) = true := by
  unfold passes at *
  rw [List.all_append,h,k]
  rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem initial_checked : passes UniformBeta.initial = true := by
  have h : UniformBeta.initial = ((prefix0 ++ prefix1) ++ (prefix2 ++ prefix3)) := by decide +kernel
  rw [h]
  exact (join (join prefix0_pass prefix1_pass) (join prefix2_pass prefix3_pass))

theorem bands_checked : passes UniformBeta.bands = true := by
  have h : UniformBeta.bands = (((((bands0 ++ bands1) ++ (bands2 ++ bands3)) ++ ((bands4 ++ bands5) ++ (bands6 ++ bands7))) ++ (((bands8 ++ bands9) ++ (bands10 ++ bands11)) ++ ((bands12 ++ bands13) ++ (bands14 ++ bands15)))) ++ ((((bands16 ++ bands17) ++ (bands18 ++ bands19)) ++ ((bands20 ++ bands21) ++ (bands22 ++ bands23))) ++ (((bands24 ++ bands25) ++ (bands26 ++ bands27)) ++ ((bands28 ++ bands29) ++ (bands30 ++ (bands31 ++ bands32)))))) := by decide +kernel
  rw [h]
  exact (join (join (join (join (join bands0_pass bands1_pass) (join bands2_pass bands3_pass)) (join (join bands4_pass bands5_pass) (join bands6_pass bands7_pass))) (join (join (join bands8_pass bands9_pass) (join bands10_pass bands11_pass)) (join (join bands12_pass bands13_pass) (join bands14_pass bands15_pass)))) (join (join (join (join bands16_pass bands17_pass) (join bands18_pass bands19_pass)) (join (join bands20_pass bands21_pass) (join bands22_pass bands23_pass))) (join (join (join bands24_pass bands25_pass) (join bands26_pass bands27_pass)) (join (join bands28_pass bands29_pass) (join bands30_pass (join bands31_pass bands32_pass))))))

end UniformBeta.Numeric
