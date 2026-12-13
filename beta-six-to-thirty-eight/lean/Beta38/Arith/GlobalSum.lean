module

/- Adapted from beta-4-22-irrationality, Beta22/Arith/GlobalSum.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Arith.GlobalCell

@[expose] public section

namespace Beta38.Arith.GL

open Beta38.Arith Finset

def bcnt (bh : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | y1 :: y2 :: ys => bh y1 y2 + bcnt bh (y2 :: ys)
  | _ => 0

theorem bsum_cons_some {bh : ℕ → ℕ → ℕ} {h y0 y1 s : ℕ} {ys : List ℕ}
    (hs : bsum bh h (y0 :: y1 :: ys) = some s) :
    y0 ≤ y1 ∧ ∃ s', bsum bh h (y1 :: ys) = some s' ∧ s = (y1 - y0) * bh y0 y1 + s' := by
  cases hb : Nat.ble y0 y1
  · simp [bsum, hb] at hs
  · refine ⟨Nat.le_of_ble_eq_true hb, ?_⟩
    cases hs' : bsum bh h (y1 :: ys) with
    | none => simp [bsum, hb, hs'] at hs
    | some s' =>
      refine ⟨s', rfl, ?_⟩
      simp only [bsum, hb, hs', Bool.cond_true, fn_eq, Option.some.injEq] at hs
      exact hs.symm

theorem card_box_le {D M a b : ℕ} (hD : 0 < D) (hab : a ≤ b) (S : Finset ℕ)
    (hS : ∀ r ∈ S, a * M < D * r ∧ D * r ≤ b * M) :
    (D : ℤ) * S.card ≤ ((b : ℤ) - a) * M + D := by
  set u := a * M / D
  set v := b * M / D
  have hsub : S ⊆ Finset.Ioc u v := by
    intro r hr
    obtain ⟨h1, h2⟩ := hS r hr
    rw [Finset.mem_Ioc]
    constructor
    · exact (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm r D]; exact h1)
    · exact (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact h2)
  have hc : S.card ≤ v - u := by
    have := Finset.card_le_card hsub
    rwa [Nat.card_Ioc] at this
  have hv : v * D ≤ b * M := Nat.div_mul_le_self _ _
  have hu : a * M < u * D + D := Nat.lt_div_mul_add hD
  have hD' : (0 : ℤ) ≤ D := by positivity
  rcases Nat.le_total u v with huv | huv
  · have hc' : (S.card : ℤ) ≤ (v : ℤ) - u := by
      have := Nat.cast_le (α := ℤ) |>.mpr hc
      rwa [Nat.cast_sub huv] at this
    have e1 : (D : ℤ) * S.card ≤ D * ((v : ℤ) - u) := mul_le_mul_of_nonneg_left hc' hD'
    have hv' : (v : ℤ) * D ≤ b * M := by exact_mod_cast hv
    have hu' : (a : ℤ) * M < u * D + D := by exact_mod_cast hu
    nlinarith
  · have : S.card = 0 := by omega
    rw [this]
    have hv' : (v : ℤ) * D ≤ b * M := by exact_mod_cast hv
    have hu' : (a : ℤ) * M < u * D + D := by exact_mod_cast hu
    have huv' : (v : ℤ) ≤ u := by exact_mod_cast huv
    have : (v : ℤ) * D ≤ u * D := mul_le_mul_of_nonneg_right huv' hD'
    simp only [Nat.cast_zero, mul_zero]
    have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
    have : (0 : ℤ) ≤ ((b : ℤ) - a) * M := mul_nonneg (by linarith) (by positivity)
    linarith

theorem bsum_bound (bh : ℕ → ℕ → ℕ) (h D M : ℕ) (hD : 0 < D) (f : ℕ → ℤ) (_hf0 : ∀ r, 0 ≤ f r) :
    ∀ (ys : List ℕ) (y0 s : ℕ), bsum bh h (y0 :: ys) = some s →
    ∀ S : Finset ℕ, (∀ r ∈ S, y0 * M < D * r ∧ D * r ≤ h * M) →
    (∀ r ∈ S, ∀ a b, a * M < D * r → D * r ≤ b * M → f r ≤ bh a b) →
    (D : ℤ) * ∑ r ∈ S, f r ≤ (s : ℤ) * M + D * bcnt bh (y0 :: ys) := by
  intro ys
  induction ys with
  | nil =>
    intro y0 s hs S hS _
    have hy : y0 = h ∧ s = 0 := by
      cases hb : Nat.beq y0 h
      · simp [bsum, hb] at hs
      · simp only [bsum, hb, Bool.cond_true, Option.some.injEq] at hs
        exact ⟨Nat.eq_of_beq_eq_true hb, hs.symm⟩
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨h1, h2⟩ := hS r hr
      rw [hy.1] at h1
      omega
    simp [hS0, bcnt, hy.2]
  | cons y1 ys ih =>
    intro y0 s hs S hS hf
    obtain ⟨hy01, s', hs', rfl⟩ := bsum_cons_some hs
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => D * r ≤ y1 * M)]
    set S1 := S.filter (fun r => D * r ≤ y1 * M)
    set S2 := S.filter (fun r => ¬ D * r ≤ y1 * M)
    have h2 := ih y1 s' hs' S2
      (by
        intro r hr
        rw [Finset.mem_filter] at hr
        exact ⟨by omega, (hS r hr.1).2⟩)
      (fun r hr => hf r (Finset.mem_filter.mp hr).1)
    have hS1 : ∀ r ∈ S1, y0 * M < D * r ∧ D * r ≤ y1 * M := by
      intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨(hS r hr.1).1, hr.2⟩
    have hcard := card_box_le hD hy01 S1 hS1
    have hsum1 : ∑ r ∈ S1, f r ≤ S1.card • (bh y0 y1 : ℤ) := by
      apply Finset.sum_le_card_nsmul
      intro r hr
      exact hf r (Finset.mem_filter.mp hr).1 y0 y1 (hS1 r hr).1 (hS1 r hr).2
    rw [nsmul_eq_mul] at hsum1
    have hD' : (0 : ℤ) ≤ D := by positivity
    have hbh : (0 : ℤ) ≤ bh y0 y1 := by positivity
    have e1 : (D : ℤ) * ∑ r ∈ S1, f r ≤ (D * S1.card) * bh y0 y1 := by
      calc (D : ℤ) * ∑ r ∈ S1, f r ≤ D * (S1.card * bh y0 y1) := mul_le_mul_of_nonneg_left hsum1 hD'
        _ = _ := by ring
    have e2 : ((D : ℤ) * S1.card) * bh y0 y1 ≤ (((y1 : ℤ) - y0) * M + D) * bh y0 y1 :=
      mul_le_mul_of_nonneg_right hcard hbh
    simp only [bcnt]
    push_cast [Nat.cast_sub hy01]
    nlinarith

theorem padicValNat_factorial_small {p m : ℕ} (hp : p.Prime) (hm : m < p * p) :
    multiplicity p m.factorial = m / p := by
  have := Fact.mk hp
  have hlog : Nat.log p m < 2 := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · exact Nat.log_lt_of_lt_pow hm0 (by rw [pow_two]; exact hm)
  rw [multiplicity_factorial hlog]
  simp

theorem sum_div_swap (p N j0 : ℕ) (hp : 0 < p) (hj : ∀ i < N, 2 * i / p ≤ j0) :
    ∑ i ∈ range N, 2 * i / p =
      ∑ j ∈ range j0, ((range N).filter (fun i => (j + 1) * p ≤ 2 * i)).card := by
  have key : ∀ i ∈ range N, 2 * i / p =
      ∑ j ∈ range j0, if (j + 1) * p ≤ 2 * i then 1 else 0 := by
    intro i hi
    rw [Finset.sum_boole]
    have : (range j0).filter (fun j => (j + 1) * p ≤ 2 * i) = range (2 * i / p) := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨-, h⟩
        have := (Nat.le_div_iff_mul_le hp).mpr h
        omega
      · intro h
        refine ⟨lt_of_lt_of_le h (hj i (mem_range.mp hi)), ?_⟩
        exact (Nat.le_div_iff_mul_le hp).mp (by omega)
    rw [this, card_range]
    simp
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_boole]
  simp

theorem sum_range_succ_two (j0 : ℕ) : 2 * ∑ j ∈ range j0, (j + 1) = j0 * (j0 + 1) := by
  induction j0 with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem sum_div_bound (p l Mn N : ℕ) (hp : 0 < p) (hl : 0 < l)
    (hlp : l * Mn < 100000000 * p) (hN : 200000000 * N = 940000000 * Mn) :
    (2 * 200000000 : ℤ) * ∑ i ∈ range N, 2 * i / p ≤
      (Mn : ℤ) * (2 * 940000000 * (940000000 / l : ℕ) -
        l * (940000000 / l : ℕ) * ((940000000 / l : ℕ) + 1)) := by
  set j0 := 940000000 / l with hj0
  have hj0l : j0 * l ≤ 940000000 := Nat.div_mul_le_self _ _
  have hj0l' : 940000000 < j0 * l + l := Nat.lt_div_mul_add hl
  -- every ⌊2i/p⌋ ≤ j₀
  have hj : ∀ i < N, 2 * i / p ≤ j0 := by
    intro i hi
    rw [hj0]
    apply Nat.le_div_iff_mul_le hl |>.mpr
    by_contra hc
    push Not at hc
    -- (2i/p) l > 940000000, so 2i ≥ (2i/p) p > ...
    set q := 2 * i / p
    have hq : q * p ≤ 2 * i := Nat.div_mul_le_self _ _
    have e1 : 940000000 * Mn < q * l * Mn := Nat.mul_lt_mul_of_pos_right hc (by
      rcases Nat.eq_zero_or_pos Mn with h0 | h0
      · subst h0; simp at hN; omega
      · exact h0)
    have e2 : q * (l * Mn) ≤ q * (100000000 * p) := Nat.mul_le_mul_left _ hlp.le
    have e3 : 100000000 * (q * p) ≤ 100000000 * (2 * i) := Nat.mul_le_mul_left _ hq
    have e4 : 200000000 * i < 200000000 * N := Nat.mul_lt_mul_of_pos_left hi (by norm_num)
    have : q * l * Mn = q * (l * Mn) := by ring
    have : q * (100000000 * p) = 100000000 * (q * p) := by ring
    omega
  rw [sum_div_swap p N j0 hp hj]
  -- each term
  have term : ∀ j ∈ range j0, (200000000 : ℤ) * ((range N).filter (fun i => (j + 1) * p ≤ 2 * i)).card ≤
      (Mn : ℤ) * (940000000 - l * (j + 1)) := by
    intro j hj'
    set c := ((j + 1) * p + 1) / 2
    have hsub : (range N).filter (fun i => (j + 1) * p ≤ 2 * i) ⊆ Finset.Ico c N := by
      intro i hi
      simp only [mem_filter, mem_range] at hi
      rw [Finset.mem_Ico]
      exact ⟨by omega, hi.1⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hjl : (j + 1) * l ≤ 940000000 := by
      have : j + 1 ≤ j0 := mem_range.mp hj'
      calc (j + 1) * l ≤ j0 * l := Nat.mul_le_mul_right _ this
        _ ≤ _ := hj0l
    have hjl' : ((j : ℤ) + 1) * l ≤ 940000000 := by exact_mod_cast hjl
    have hM0 : (0 : ℤ) ≤ Mn := by positivity
    rcases Nat.le_total c N with hcN | hcN
    · have hc' : (((range N).filter (fun i => (j + 1) * p ≤ 2 * i)).card : ℤ) ≤ (N : ℤ) - c := by
        have := Nat.cast_le (α := ℤ) |>.mpr hcard
        rwa [Nat.cast_sub hcN] at this
      have hc2 : (j + 1) * p ≤ 2 * c := by omega
      have hc2' : ((j : ℤ) + 1) * p ≤ 2 * c := by exact_mod_cast hc2
      have hN' : (200000000 : ℤ) * N = 940000000 * Mn := by exact_mod_cast hN
      have hlp' : (l : ℤ) * Mn < 100000000 * p := by exact_mod_cast hlp
      have e1 : ((j : ℤ) + 1) * (l * Mn) ≤ ((j : ℤ) + 1) * (100000000 * p) :=
        mul_le_mul_of_nonneg_left hlp'.le (by positivity)
      nlinarith
    · have : ((range N).filter (fun i => (j + 1) * p ≤ 2 * i)).card = 0 := by omega
      rw [this]
      simp only [Nat.cast_zero, mul_zero]
      exact mul_nonneg hM0 (by linarith)
  have hsum := Finset.sum_le_sum term
  rw [← Finset.mul_sum] at hsum
  have hgauss : (2 : ℤ) * ∑ j ∈ range j0, ((j : ℤ) + 1) = (j0 : ℤ) * (j0 + 1) := by
    have := sum_range_succ_two j0
    exact_mod_cast this
  have hexp : ∑ j ∈ range j0, ((940000000 : ℤ) - l * (j + 1)) =
      940000000 * j0 - l * ∑ j ∈ range j0, ((j : ℤ) + 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  rw [← Finset.mul_sum, hexp] at hsum
  push_cast
  nlinarith

theorem factCharge_le (p n l : ℕ) (hp : p.Prime) (hl : 0 < l)
    (hlp : l * bN n < 100000000 * p) (hpp : 2 * Nn n < p * p)
    (rows cols : Fin (Kn n) ↪ Fin (Nn n)) :
    (200000000 : ℤ) * factCharge p n rows cols ≤
      (bN n : ℤ) * (2 * 940000000 * (940000000 / l : ℕ) -
        l * (940000000 / l : ℕ) * ((940000000 / l : ℕ) + 1)) := by
  have hall : ∀ e : Fin (Kn n) ↪ Fin (Nn n),
      ∑ k, multiplicity p (2 * (e k).val).factorial ≤ ∑ i ∈ range (Nn n), 2 * i / p := by
    intro e
    have h1 : ∑ k, multiplicity p (2 * (e k).val).factorial =
        ∑ i ∈ (Finset.univ.map e), multiplicity p (2 * i.val).factorial := by
      rw [Finset.sum_map]
    have h2 : ∑ i ∈ (Finset.univ.map e), multiplicity p (2 * i.val).factorial ≤
        ∑ i : Fin (Nn n), multiplicity p (2 * i.val).factorial :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 : ∑ i : Fin (Nn n), multiplicity p (2 * i.val).factorial =
        ∑ i ∈ range (Nn n), 2 * i / p := by
      rw [Finset.sum_range (fun i => 2 * i / p)]
      apply Finset.sum_congr rfl
      intro i _
      apply padicValNat_factorial_small hp
      have := i.isLt
      omega
    omega
  have hN : 200000000 * Nn n = 940000000 * bN n := by unfold Nn bN; ring
  have hb := sum_div_bound p l (bN n) (Nn n) hp.pos hl hlp hN
  have hr := hall rows
  have hc := hall cols
  unfold factCharge
  have : (factCharge p n rows cols : ℤ) ≤ 2 * ∑ i ∈ range (Nn n), ((2 * i / p : ℕ) : ℤ) := by
    unfold factCharge
    push_cast
    have hr' : (∑ k, (multiplicity p (2 * (rows k).val).factorial : ℤ)) ≤
        ∑ i ∈ range (Nn n), ((2 * i / p : ℕ) : ℤ) := by exact_mod_cast hr
    have hc' : (∑ k, (multiplicity p (2 * (cols k).val).factorial : ℤ)) ≤
        ∑ i ∈ range (Nn n), ((2 * i / p : ℕ) : ℤ) := by exact_mod_cast hc
    linarith
  unfold factCharge at this
  push_cast at hb this ⊢
  linarith

end Beta38.Arith.GL
