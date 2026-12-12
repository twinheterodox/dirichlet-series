module

public import UniformBeta.Conversion
public import UniformBeta.Data
public import UniformBeta.Checked

@[expose] public section
namespace UniformBeta.Numeric
open PowerSeries FifteenBeta.IntervalSeed Finset

set_option maxHeartbeats 2000000

theorem sum_rows (x : ℕ → ℕ → ℕ) (y : ℕ → F)
    (h68 : (x 29 1 : F) = y 68)
    (h69 : (x 28 66 : F) = y 69)
    (h70 : (x 27 30 : F) = y 70)
    (h71 : (x 26 46 : F) = y 71)
    (h72 : (x 25 17 : F) = y 72)
    (h73 : (x 24 39 : F) = y 73)
    (h74 : (x 23 43 : F) = y 74)
    (h75 : (x 22 39 : F) = y 75)
    (h76 : (x 21 12 : F) = y 76)
    (h77 : (x 20 52 : F) = y 77)
    (h78 : (x 19 60 : F) = y 78)
    (h79 : (x 18 25 : F) = y 79)
    (h80 : (x 17 24 : F) = y 80)
    (h81 : (x 16 43 : F) = y 81)
    (h82 : (x 15 43 : F) = y 82)
    (h83 : (x 14 24 : F) = y 83)
    (h84 : (x 13 25 : F) = y 84)
    (h85 : (x 12 60 : F) = y 85)
    (h86 : (x 11 52 : F) = y 86)
    (h87 : (x 10 12 : F) = y 87)
    (h88 : (x 9 39 : F) = y 88)
    (h89 : (x 8 43 : F) = y 89)
    (h90 : (x 7 39 : F) = y 90)
    (h91 : (x 6 17 : F) = y 91)
    (h92 : (x 5 46 : F) = y 92)
    (h93 : (x 4 30 : F) = y 93)
    (h94 : (x 3 66 : F) = y 94)
    (h95 : (x 2 1 : F) = y 95)
    : ((((weights.map fun i ↦ x i.1 i.2).sum % 67 : ℕ) : F)) =
      ∑ i ∈ peaks, y i.val := by
  rw [ZMod.natCast_mod,peaks]
  repeat' rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [weights,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Nat.cast_add]
  exact
    (congrArg₂ (· + ·) h68
    (congrArg₂ (· + ·) h69
    (congrArg₂ (· + ·) h70
    (congrArg₂ (· + ·) h71
    (congrArg₂ (· + ·) h72
    (congrArg₂ (· + ·) h73
    (congrArg₂ (· + ·) h74
    (congrArg₂ (· + ·) h75
    (congrArg₂ (· + ·) h76
    (congrArg₂ (· + ·) h77
    (congrArg₂ (· + ·) h78
    (congrArg₂ (· + ·) h79
    (congrArg₂ (· + ·) h80
    (congrArg₂ (· + ·) h81
    (congrArg₂ (· + ·) h82
    (congrArg₂ (· + ·) h83
    (congrArg₂ (· + ·) h84
    (congrArg₂ (· + ·) h85
    (congrArg₂ (· + ·) h86
    (congrArg₂ (· + ·) h87
    (congrArg₂ (· + ·) h88
    (congrArg₂ (· + ·) h89
    (congrArg₂ (· + ·) h90
    (congrArg₂ (· + ·) h91
    (congrArg₂ (· + ·) h92
    (congrArg₂ (· + ·) h93
    (congrArg₂ (· + ·) h94
      h95)))))))))))))))))))))))))))

theorem check_correct {q r : ℕ} (hq : 0 < q) (hr : 8*r ≤ 9*q) (hm : q ≤ 18000) :
    (check q r : F) = reduced q r :=
  sum_rows (row q r) (fun i => contribution i q r (numCode i) (denCode i))
    (row_correct weight68 hq hr hm)
    (row_correct weight69 hq hr hm)
    (row_correct weight70 hq hr hm)
    (row_correct weight71 hq hr hm)
    (row_correct weight72 hq hr hm)
    (row_correct weight73 hq hr hm)
    (row_correct weight74 hq hr hm)
    (row_correct weight75 hq hr hm)
    (row_correct weight76 hq hr hm)
    (row_correct weight77 hq hr hm)
    (row_correct weight78 hq hr hm)
    (row_correct weight79 hq hr hm)
    (row_correct weight80 hq hr hm)
    (row_correct weight81 hq hr hm)
    (row_correct weight82 hq hr hm)
    (row_correct weight83 hq hr hm)
    (row_correct weight84 hq hr hm)
    (row_correct weight85 hq hr hm)
    (row_correct weight86 hq hr hm)
    (row_correct weight87 hq hr hm)
    (row_correct weight88 hq hr hm)
    (row_correct weight89 hq hr hm)
    (row_correct weight90 hq hr hm)
    (row_correct weight91 hq hr hm)
    (row_correct weight92 hq hr hm)
    (row_correct weight93 hq hr hm)
    (row_correct weight94 hq hr hm)
    (row_correct weight95 hq hr hm)

theorem certified (hc : NewBound) {l : Table} (h : passes l = true) : Valid l := by
  intro q r hqr
  have hp : pass q r = true := List.all_eq_true.mp h (q,r) hqr
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hp
  obtain ⟨⟨hq,hl,hu,hm⟩,hn⟩ := hp
  apply success_of_reduced hc peak_properties hq hl hu
  rw [← check_correct hq hu hm]
  intro he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (show check q r < 67 from Nat.mod_lt _ (by decide)),ZMod.val_zero] at hv
  exact hn hv

end UniformBeta.Numeric
