module

public import ShiftedEvenBeta.LogCheck

@[expose] public section

namespace ShiftedEvenBeta

open Certificates

/-- A certificate for a single interval. Every input is an integer comparison. -/
theorem individual_of_tests (build : FormsConstruction) (m B a t : ℕ)
    (hm : Odd m) (hB : 0 < B) (ha : Even a) (hdeg : 5 * (m * oddTotientSum B) < a)
    (ht : 0 < t) (hf : saddleL m B a t < saddleR m B a t)
    (hU : rateL m B a t < rateR m B a) : B ≤ irrationalCount m (a + m - 1) := by
  apply count_of_tests build hm hB ha hdeg _ exp_lt (saddle_check ht hf) (rate_check hU)
  have hv : (0 : ℝ) < scale := by norm_num [scale]
  positivity

open LogCheck hiding scale

/-- Compare the products by bounding the logarithm of each base before
multiplication by its exponent. This avoids reducing very large powers. -/
theorem individual_of_logs (build : FormsConstruction) (m B a t : ℕ)
    (hm : Odd m) (hB : 0 < B) (ha : Even a) (hdeg : 5 * (m * oddTotientSum B) < a)
    (ht : 0 < t)
    (hf : m * oddTotientSum B * high (t+10*scale) + a * high (t+4*scale) <
          m * oddTotientSum B * low t + a * low (t+6*scale))
    (hU : (m-1) * high num + m * high (normalizer B) +
          5*(m*oddTotientSum B) * high (t+10*scale) + a * high (4*num) <
          (m-1) * low den + 5*(m*oddTotientSum B) * low scale + a * low (27*den)) :
    B ≤ irrationalCount m (a + m - 1) := by
  have hs : 0 < scale := by decide
  have hn : 0 < num := by decide
  have hd : 0 < den := by decide
  apply individual_of_tests build m B a t hm hB ha hdeg ht
  · exact Bounds.lt
      (((bounds (t+10*scale) (by positivity)).pow (m*oddTotientSum B)).mul
        ((bounds (t+4*scale) (by positivity)).pow a))
      (((bounds t ht).pow (m*oddTotientSum B)).mul ((bounds (t+6*scale) (by positivity)).pow a)) hf
  · exact Bounds.lt
      (((((bounds num hn).pow (m-1)).mul ((bounds (normalizer B) (normalizer_pos B)).pow m)).mul
        ((bounds (t+10*scale) (by positivity)).pow (5*(m*oddTotientSum B)))).mul
          ((bounds (4*num) (by positivity)).pow a))
      ((((bounds den hd).pow (m-1)).mul ((bounds scale hs).pow (5*(m*oddTotientSum B)))).mul
          ((bounds (27*den) (by positivity)).pow a)) hU

set_option maxHeartbeats 1500000 in
/-- All 21 parameter choices are checked using kernel reduction on naturals. -/
theorem individual_of_construction (build : FormsConstruction) {m B s : ℕ}
    (h : (m, B, s) ∈ endpoints) : B ≤ irrationalCount m s := by
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · apply individual_of_logs build 1 1 18 6840769787
    all_goals decide +kernel
  · apply individual_of_logs build 3 1 52 8990242707
    all_goals decide +kernel
  · apply individual_of_logs build 5 1 88 8058770219
    all_goals decide +kernel
  · apply individual_of_logs build 7 1 122 8645702609
    all_goals decide +kernel
  · apply individual_of_logs build 19 1 334 8128626097
    all_goals decide +kernel
  · apply individual_of_logs build 99 1 1740 8139263515
    all_goals decide +kernel
  · apply individual_of_logs build 1 2 70 779653543
    all_goals decide +kernel
  · apply individual_of_logs build 3 2 210 779653543
    all_goals decide +kernel
  · apply individual_of_logs build 19 2 1326 802189083
    all_goals decide +kernel
  · apply individual_of_logs build 1 3 186 209524585
    all_goals decide +kernel
  · apply individual_of_logs build 3 3 556 217777167
    all_goals decide +kernel
  · apply individual_of_logs build 19 3 3520 218664559
    all_goals decide +kernel
  · apply individual_of_logs build 1 4 360 132983689
    all_goals decide +kernel
  · apply individual_of_logs build 3 4 1084 127565704
    all_goals decide +kernel
  · apply individual_of_logs build 19 4 6860 128687674
    all_goals decide +kernel
  · apply individual_of_logs build 1 5 554 73398877
    all_goals decide +kernel
  · apply individual_of_logs build 3 5 1662 73398877
    all_goals decide +kernel
  · apply individual_of_logs build 19 5 10528 73234178
    all_goals decide +kernel
  · apply individual_of_logs build 1 10 2794 11821809
    all_goals decide +kernel
  · apply individual_of_logs build 3 10 8382 11821809
    all_goals decide +kernel
  · apply individual_of_logs build 19 10 53092 11803601
    all_goals decide +kernel

end ShiftedEvenBeta
