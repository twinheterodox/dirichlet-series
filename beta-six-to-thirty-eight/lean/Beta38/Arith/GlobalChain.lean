module

public import Beta38.Arith.GlobalAsm
public import Beta38.Arith.GlobalData.D00
public import Beta38.Arith.GlobalData.D01
public import Beta38.Arith.GlobalData.D02
public import Beta38.Arith.GlobalData.D03
public import Beta38.Arith.GlobalData.D04
public import Beta38.Arith.GlobalData.D05
public import Beta38.Arith.GlobalData.D06
public import Beta38.Arith.GlobalData.D07
public import Beta38.Arith.GlobalData.D08
public import Beta38.Arith.GlobalData.D09
public import Beta38.Arith.GlobalData.D10
public import Beta38.Arith.GlobalData.D11
public import Beta38.Arith.GlobalData.D12
public import Beta38.Arith.GlobalData.D13
public import Beta38.Arith.GlobalData.D14
public import Beta38.Arith.GlobalData.D15
public import Beta38.Arith.GlobalData.D16
public import Beta38.Arith.GlobalData.D17
public import Beta38.Arith.GlobalData.D18
public import Beta38.Arith.GlobalData.D19
public import Beta38.Arith.GlobalData.D20
public import Beta38.Arith.GlobalData.D21
public import Beta38.Arith.GlobalData.D22
public import Beta38.Arith.GlobalData.D23
public import Beta38.Arith.GlobalData.D24

@[expose] public section

namespace Beta38.Arith.GL

def allChunks : List (ℕ × ℕ × ℕ × List (ℕ × ℤ × ℕ)) := [
  (238034, 0, 1213095621023224, D00Data),
  (281920, 0, 1313408178968391, D01Data),
  (336250, 0, 1535822880259498, D02Data),
  (403802, 0, 1789615517741264, D03Data),
  (481385, 0, 1955836507924962, D04Data),
  (578770, 0, 2338742255641402, D05Data),
  (691891, 0, 2609485383853511, D06Data),
  (833720, 0, 3161674804551885, D07Data),
  (1011428, 0, 3810223917223707, D08Data),
  (1233333, 0, 4636446498784616, D09Data),
  (1533497, 0, 6105476264553374, D10Data),
  (1956862, 0, 8351057325588089, D11Data),
  (2536672, 0, 11172569387087442, D12Data),
  (3475000, 0, 17586475098363065, D13Data),
  (5016666, 0, 28537557684024918, D14Data),
  (7434047, 0, 43441979183508665, D15Data),
  (11897221, 0, 81305431785952779, D16Data),
  (19480000, 0, 135689974919524961, D17Data),
  (33466666, 0, 252881839091879661, D18Data),
  (60155207, 0, 508559461269067760, D19Data),
  (100600000, 0, 416854592250717236, D20Data),
  (168400000, 0, 531275839568606326, D21Data),
  (340800000, 0, 616569989900628980, D22Data),
  (700800000, 0, 335704320000000000, D23Data),
  (1000000000, 0, 57482487812500000, D24Data)]

theorem allChunks_ok : ChainOK 200000 allChunks :=
  ⟨D00OK, D01OK, D02OK, D03OK, D04OK, D05OK, D06OK, D07OK, D08OK, D09OK, D10OK, D11OK, D12OK, D13OK, D14OK, D15OK, D16OK, D17OK, D18OK, D19OK, D20OK, D21OK, D22OK, D23OK, D24OK, trivial⟩

theorem allChunks_end : chainEnd 200000 allChunks = 1000000000 := rfl

theorem allChunks_sum : chainS allChunks = -3075883403107975716 := by
  simp only [allChunks, chainS]
  norm_num

end Beta38.Arith.GL
