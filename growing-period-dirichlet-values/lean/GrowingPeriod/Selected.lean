module

public import GrowingPeriod.Universal

@[expose] public section
noncomputable section
namespace GrowingPeriod.Selected
open AsymptoticBeta PeriodicDirichlet Finset

/-- A reflection-stable set of proper shifts with an integral multiplier. -/
structure Selection where
  T : Finset ℚ
  A : ℕ
  apos : 0 < A
  paid : ∀ n, ∏ t ∈ T, payment n t.den ∣ A ^ n
  pos : ∀ t ∈ T, 0 < t ∧ t < 1
  reflect : ∀ t ∈ T, 1-t ∈ T

section
open Polynomial BetaCommon
variable {s n a b : ℕ}

theorem selected_integral (U : Selection) (n : ℕ) (a : ℤ) :
    IntegralAtScale (n.lcmUpto:ℚ)
      (atPoint (a:ℚ) (gridPoly (U.T) n (U.A))) := by
  let T := U.T
  obtain ⟨z,hz⟩ := U.paid n
  have hz' : (U.A:ℚ)^n = (∏ t ∈ T, (payment n t.den:ℚ)) * z := by
    exact_mod_cast hz
  have he : gridPoly T n (U.A) = C (z:ℚ) * ∏ t ∈ T, paid n t := by
    simp only [gridPoly,paid,prod_mul_distrib,← map_prod,prod_div_distrib,prod_const]
    rw [← mul_assoc,← map_mul,hz']
    ring_nf
  rw [he,map_mul,atPoint_C,map_prod]
  exact (int_const _ _).mul (IntegralAtScale.prod _ _ fun t _ ↦ paid_integral n t a)

theorem selected_expansion (U : Selection) (hn : 0 < n)
    (hd : n*(U.T).card + a + b < n*s) :
    ∃ c : Table n s, Expands (topPoly (U.T) s (U.A) n a b) c ∧
      integralTable c := by
  obtain ⟨c,hc⟩ := exists_partial_fraction_numerators polePoint (polePoint_injective n)
    (topPoly (U.T) s (U.A) n a b) (topPoly_degree hd)
  refine ⟨c,hc,?_⟩
  intro i j
  apply coeff_integral _ hc i j
  rw [map_mul,map_mul,show polePoint i = ((-(i.val:ℤ)):ℚ) by simp [polePoint]]
  exact ((selected_integral U n _).mul (basis_integral hn a _)).mul (basis_integral hn b _)

end

variable {D q n s δ k a b m : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q : Finset ℕ} {U : Selection}

structure Eligible (Q : Finset ℕ) (U : Selection) (f : ZMod D → ℚ) : Prop where
  positive : ∀ q ∈ Q, 0 < q
  divides : ∀ q ∈ Q, D ∣ q
  cover : ∀ q ∈ Q, ∀ a : ℕ, 0 < a → a < q → f a ≠ 0 → (a:ℚ)/q ∈ U.T

omit [NeZero D] in
theorem Eligible.cast_zero (h : Eligible Q U f) (hq : q ∈ Q) : (q:ZMod D) = 0 :=
  (ZMod.natCast_eq_zero_iff ..).mpr (h.divides q hq)

theorem Eligible.shift (h : Eligible Q U f) (hq : q ∈ Q) (i l : ℕ) :
    f (↑(i*q+l:ℕ)+1) = f (l+1) := by simp [h.cast_zero hq]

theorem Eligible.decompose (h : Eligible Q U f) (hq : q ∈ Q) {l : ℕ} (hl : l < n*q)
    (hf : f (l+1) ≠ 0) :
    (∃ t ∈ U.T, ∃ r < n, sample q l = (r:ℚ) + t) ∨
    (∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ sample q l = a) := by
  have hp := h.positive _ hq
  have hm := Nat.mod_lt l hp
  have hd := (Nat.div_lt_iff_lt_mul hp).mpr hl
  have he : sample q l = (↑(l/q:ℕ):ℚ) + sample q (l%q) := by
    rw [← sample_shift hp,Nat.div_add_mod']
  by_cases ht : l%q+1 < q
  · have hm' : f (↑(l%q:ℕ)+1) ≠ 0 := by rw [← h.shift hq (l/q),Nat.div_add_mod'];exact hf
    exact Or.inl ⟨_,by simpa [sample] using h.cover q hq (l%q+1) (by omega) ht (by simpa using hm'),
      l/q,hd,he⟩
  have hs : sample q (l%q) = 1 := by
    rw [sample,show (↑(l%q:ℕ):ℚ)+1 = q by exact_mod_cast (show l%q+1=q by omega),
      div_self (by positivity)]
  exact Or.inr ⟨l/q+1,Nat.succ_pos _,hd,by rw [he,hs,Nat.cast_add,Nat.cast_one]⟩

def selected_sides (U : Selection) (W : Coeffs Q f δ s) (t : ↥(U.T)) : ℝ × ℝ :=
  (aggregate W t.val, (-1:ℝ)^δ * aggregate W (1-t.val))

omit [NeZero D] in
theorem selected_last_gt (H : Eligible Q U f) (W : Coeffs Q f δ s) : D < W.x (Fin.last W.k) := by
  let i := Fin.last W.k
  by_contra! h
  have ht : ∑ j, W.w j = W.w i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    have hl := W.x.strictMono (lt_of_le_of_ne (Fin.le_last _) hj)
    have hd := Nat.le_of_dvd (H.positive _ (W.mem j)) (H.divides _ (W.mem j))
    exact (not_lt.mpr (h.trans hd) hl).elim
  exact W.last (ht.symm.trans W.zero)

theorem selected_discrepancy_mem (H : Eligible Q U f) (hq : q ∈ Q) {j : ℕ}
    (hj : j+1 < q) (hne : discrepancy f δ (j+1) ≠ 0) :
    sample q j ∈ U.T := by
  have hp := H.positive _ hq
  by_cases h : f (j+1) ≠ 0
  · simpa [sample] using H.cover q hq (j+1) (by omega) hj (by simpa using h)
  have h' : f (↑(q-(j+1):ℕ)) ≠ 0 := by
    rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one,H.cast_zero hq,zero_sub]
    intro he
    exact hne (by rw [discrepancy,not_not.mp h,he,mul_zero,sub_zero])
  have ht := U.reflect _ (H.cover q hq _ (by omega) (by omega) h')
  rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one] at ht
  convert ht using 1
  unfold sample
  field_simp
  ring

theorem selected_leading_discrepancy (H : Eligible Q U f) (W : Coeffs Q f δ s) (h : ¬ Matches f δ) :
    ∃ t, (selected_sides U W t).1 ≠ (selected_sides U W t).2 := by
  obtain ⟨j,hj,hne,hm⟩ := first_discrepancy h
  let i := Fin.last W.k
  let q := W.x i
  have hp : 0 < q := H.positive _ (W.mem i)
  have hl : j+1 < q := by have : D < q := selected_last_gt H W;omega
  let t := sample q j
  have ht : t ∈ U.T := selected_discrepancy_mem H (W.mem i) hl hne
  refine ⟨⟨t,ht⟩,?_⟩
  change aggregate W t ≠ (-1:ℝ)^δ * aggregate W (1-t)
  apply sub_ne_zero.mp
  have he : aggregate W t - (-1:ℝ)^δ * aggregate W (1-t) =
      ∑ b, (W.w b:ℝ) * rowValue (discrepancy f δ) (W.x b) t := by
    unfold aggregate
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← row_diff (H.positive _ (W.mem b)) (H.cast_zero (W.mem b))]
    ring
  rw [he,sum_eq_single_of_mem i (mem_univ _)]
  · apply mul_ne_zero (Int.cast_ne_zero.mpr W.last)
    unfold rowValue
    rw [sum_eq_single_of_mem j (mem_range.mpr (by change j < q-1;omega))]
    · rw [ite_eq_left (show sample (W.x i) j = t from rfl)]
      exact Rat.cast_ne_zero.mpr hne
    intro a _ ha
    apply ite_eq_right
    intro hx
    change sample q a = sample q j at hx
    unfold sample at hx
    apply ha
    exact_mod_cast add_right_cancel ((div_left_inj₀ (by positivity : (q:ℚ) ≠ 0)).mp hx)
  intro b _ hb
  have hlt : W.x b < q := W.x.strictMono (lt_of_le_of_ne (Fin.le_last _) hb)
  have hb' := H.positive _ (W.mem b)
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun a _ ↦ ?_
  split
  case isFalse => rfl
  case isTrue h =>
    change sample (W.x b) a = sample q j at h
    unfold sample at h
    have he := (div_eq_div_iff (by positivity) (by positivity)).mp h
    have ha : a < j := by
      by_contra! hn
      have he' : ((j:ℚ)+1)*W.x b < ((a:ℚ)+1)*q := by
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (show (j:ℚ)+1 ≤ a+1 by exact_mod_cast Nat.add_le_add_right hn 1) (by positivity))
          (mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by positivity))
      exact he'.ne he.symm
    rw [hm a ha,Rat.cast_zero]

open Filter
open scoped Topology

open BetaCommon

theorem selected_entry_sum (H : Eligible Q U f) (hq : q ∈ Q) (c : Table n s) (l : ℕ) :
    entry f q c l = ∑ i, ∑ j, (scaled q c i j : ℝ) * seriesTerm f (ord j) (i.val*q+l) := by
  simp only [entry,value,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (sample q l),← sample_shift (H.positive _ hq),sample,div_pow,
    div_div_eq_mul_div,scaled,seriesTerm,H.shift hq]
  push_cast
  ring

theorem selected_form_limit (H : Eligible Q U f) (hq : q ∈ Q) (c : Table n s)
    (hz : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    Tendsto (fun N ↦ ∑ l ∈ range N, entry f q c l) atTop (𝓝 (linearForm f q c)) := by
  have hp (i : Pole n) (j : Fin s) :=
    (shift_diff f (ord_pos j) (i.val*q)).const_mul (scaled q c i j:ℝ)
  have hs := tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum univ fun j _ ↦ hp i j
  have hm := tendsto_finsetSum univ fun j _ ↦ main_limit f q c hz j
  have he : (∑ i, ∑ j, (scaled q c i j:ℝ) * (-∑ l ∈ range (i.val*q), seriesTerm f (ord j) l)) =
      (PeriodicDirichlet.correction f q c:ℝ) := by
    simp only [PeriodicDirichlet.correction,scaled,Rat.cast_neg,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_one,seriesTerm,mul_neg,sum_neg_distrib]
  rw [he] at hs
  refine (hs.add hm).congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [selected_entry_sum H hq,mul_sub,sum_sub_distrib,Rat.cast_sum,sum_mul]
  rw [sum_comm (s := range N)]
  rw [sum_comm (s := univ) (t := univ) (f := fun (j : Fin s) (i : Pole n) ↦
    (scaled q c i j:ℝ) * ∑ l ∈ range N, seriesTerm f (ord j) l),sub_add_cancel]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm (s := range N)]
  simp only [mul_sum]

theorem selected_samples (H : Eligible Q U f) (hq : q ∈ Q) (g : ℚ → ℝ) :
    (∑ t ∈ U.T, rowValue f q t * g t) + (f 0:ℝ) * g 1 =
      ∑ j ∈ range q, (f (j+1):ℝ) * g (sample q j) := by
  have hp := H.positive q hq
  have hx : sample q (q-1) = 1 := by
    rw [sample,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,div_self (by positivity)]
  have hf : f (↑(q-1:ℕ) + 1) = f 0 := by
    rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,H.cast_zero hq]
  conv_rhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ q from hp)]
  rw [sum_range_succ,hx,hf]
  congr 1
  simp only [rowValue,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  by_cases ht : f (j+1) = 0
  · simp [ht]
  have hm : sample q j ∈ U.T := by
    simpa [sample] using H.cover q hq (j+1) (by omega) (by omega) (by simpa using ht)
  rw [sum_eq_single_of_mem _ hm]
  · simp
  intro t _ h
  rw [ite_eq_right (Ne.symm h),zero_mul]

theorem selected_row_prefix (H : Eligible Q U f) (hq : q ∈ Q) (c : Table n s) (N : ℕ) :
    (∑ t ∈ U.T, rowValue f q t * (∑ l ∈ range N, (value c (l+t):ℝ))) +
      (f 0:ℝ) * ∑ l ∈ range N, (value c (l+1):ℝ) =
      ∑ j ∈ range (N*q), entry f q c j := by
  rw [selected_samples H hq (fun t ↦ ∑ l ∈ range N, (value c (l+t):ℝ))]
  simp only [mul_sum]
  rw [sum_comm,← batches]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [entry,sample_shift (H.positive _ hq),H.shift hq]

def selected_gridPrefix (U : Selection) (W : Coeffs Q f δ s) (c : Table n s) (N : ℕ) : ℝ :=
  ∑ t : ↥(U.T), ∑ l ∈ range N, aggregate W t.val * (value c (l+t.val):ℝ)

theorem selected_collect (H : Eligible Q U f) (W : Coeffs Q f δ s) (c : Table n s)
    (hz : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    Tendsto (selected_gridPrefix U W c) atTop (𝓝 (∑ i, (W.w i:ℝ) * linearForm f (W.x i) c)) := by
  have ht (i : Fin (W.k+1)) : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ range (N*W.x i), entry f (W.x i) c j) atTop
      (𝓝 (linearForm f (W.x i) c)) := by
    have h : Tendsto (fun N : ℕ ↦ N*W.x i) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_right N (H.positive _ (W.mem i))) tendsto_id
    exact (selected_form_limit H (W.mem i) c hz).comp h
  refine (tendsto_finsetSum univ fun i _ ↦ (ht i).const_mul (W.w i:ℝ)).congr'
    (Eventually.of_forall fun N ↦ ?_)
  have hw : (∑ i, (W.w i:ℝ)) = 0 := by exact_mod_cast W.zero
  simp only [← selected_row_prefix H (W.mem _),mul_add,sum_add_distrib]
  rw [← sum_mul,hw,zero_mul,add_zero]
  unfold selected_gridPrefix
  simp only [← mul_sum]
  rw [show (∑ t : ↥(U.T), aggregate W t.val * ∑ l ∈ range N, (value c (l+t.val):ℝ)) =
      ∑ t ∈ U.T, aggregate W t * ∑ l ∈ range N, (value c (l+t):ℝ) from
        sum_attach (U.T) (fun t ↦ aggregate W t * ∑ l ∈ range N, (value c (l+t):ℝ))]
  simp only [aggregate,sum_mul,mul_assoc]
  rw [sum_comm (s := U.T)]
  exact sum_congr rfl fun i _ ↦ mul_sum _ _ _

section
open BetaCommon
variable {c : Table n s}

theorem selected_sample_integral (H : Eligible Q U f) (hq : q ∈ Q)
    (hc : integralTable c) (hz : zeros (U.T) c)
    (i : Pole n) {l : ℕ} (hl : l < i.val*q) (hf : f (l+1) ≠ 0) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ∑ j, c i j / (sample q l)^ord j := by
  rcases H.decompose hq hl hf with ⟨t,ht,r,hr,he⟩|⟨a,ha,hu,he⟩
  case inr =>
    rw [he]
    exact endpoint_ok hc i a ha (hu.trans (Nat.le_of_lt_succ i.isLt))
  let A (k : ℕ) (j : Fin s) := if hk : k < n+1 then c ⟨k,hk⟩ j else 0
  have hi (k : ℕ) (hk : k ≤ n) (j : Fin s) (_ : j ∈ univ) :
      ∃ z : ℤ, (z : ℚ) = ((1 : ℕ) * (n.lcmUpto : ℚ))^(s-ord j) * A k j := by
    have hk' : k < n+1 := by omega
    rw [show s-ord j = j.val by unfold ord;omega]
    simpa only [A,dite_eq_left hk',Nat.cast_one,one_mul] using hc ⟨k,hk'⟩ j
  have h0 : ∑ k ∈ range (n+1), ∑ j : Fin s, A k j /
      (sample q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin s, A k j /
      (sample q l + ((1:ℕ):ℚ)*((k:ℚ)-i.val))^ord j)]
    have hh (k : ℕ) : sample q l + ((1:ℕ):ℚ) * ((k:ℚ)-i.val) = r+t-i.val+k := by
      rw [he,Nat.cast_one];ring
    simpa only [hh,A,dite_eq_left (Fin.isLt _),value] using hz t ht i r hr
  have h := grouped_pole_integral 1 (Nat.le_of_lt_succ i.isLt) univ ord
    (fun j _ ↦ Nat.sub_le s j.val) _ A hi h0
  simpa only [A,dite_eq_left i.isLt,Nat.cast_one,one_mul] using h

theorem selected_correction_integral (H : Eligible Q U f) (W : Coeffs Q f δ s)
    (u : Fin (W.k+1)) (hc : integralTable c) (hz : zeros (U.T) c) :
    ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s * ((W.w u:ℚ) * PeriodicDirichlet.correction f (W.x u) c) := by
  rw [correction_groups,mul_neg,mul_neg]
  suffices H' : ∃ z : ℤ, (z:ℚ) = (n.lcmUpto:ℚ)^s *
      ((W.w u:ℚ) * ∑ i, ∑ l ∈ range (i.val*W.x u), f (l+1) *
      ∑ j, c i j / (sample (W.x u) l)^ord j) by
    obtain ⟨z,h⟩ := H'
    exact ⟨-z, by rw [Int.cast_neg,h]⟩
  rw [mul_sum]
  apply integral_mul_sum
  intro i _
  rw [mul_sum]
  apply integral_mul_sum
  intro l hl
  by_cases hf : f (l+1) = 0
  · exact ⟨0,by simp [hf]⟩
  obtain ⟨z,hz⟩ := selected_sample_integral H (W.mem u) hc hz i (mem_range.mp hl) hf
  obtain ⟨v,hv⟩ := W.integral u (l+1)
  exact ⟨v*z,by rw [Int.cast_mul,hv,hz];ring⟩

theorem selected_eliminate (H : Eligible Q U f) (W : Coeffs Q f δ s)
    (hc : integralTable c) (hz : zeros (U.T) c)
    (ho : ∀ j, ord j % 2 ≠ δ → ∑ i, c i j = 0)
    (hh : ∀ j, ord j = 1 → ∑ i, c i j = 0) :
    whole ((n.lcmUpto:ℝ)^s * ∑ i, (W.w i:ℝ)*linearForm f (W.x i) c) := by
  rw [split_weighted,mul_add,mul_sum,mul_sum]
  apply whole.add
  · apply whole.sum
    intro i
    obtain ⟨z,h⟩ := selected_correction_integral H W i hc hz
    exact ⟨z,by simpa using congrArg (fun x : ℚ ↦ (x:ℝ)) h⟩
  apply whole.sum
  intro j
  by_cases h : ord j = 1 ∨ ord j % 2 ≠ δ
  · have h0 := h.elim (hh j) (ho j)
    rw [← Rat.cast_sum,h0,Rat.cast_zero,zero_mul,mul_zero]
    exact ⟨0,Int.cast_zero⟩
  push Not at h
  rw [← mul_assoc]
  exact (table_sum hc j).mul (W.clears _ (by have := ord_pos j;omega) (Nat.sub_le ..) h.2)

end

section
variable {c : Table (2*k) s}

def selected_gridTerm (U : Selection) (W : Coeffs Q f δ s) (k a b : ℕ) (i : Atom (U.T)) :=
  sideMasses (selected_sides U W) s (U.A) k i *
    ((realBasis k (2*k) a).eval (atom i) * (realBasis k (2*k) b).eval (atom i)) /
    (E (2*k) a * E (2*k) b)

omit [NeZero D] in
theorem selected_plus_term (_H : Eligible Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (U.T) s (U.A) (2*k) a b) c)
    (t : ↥(U.T)) (l : ℕ) :
    selected_gridTerm U W k a b (plus k (t,l)) = aggregate W t.val * (value c (l+t.val):ℝ) := by
  have ht := (U.pos _ t.property).1
  have he : ((l+t.val:ℚ):ℝ) = atom (plus k (t,l)) - k := by
    simp only [atom,plus]
    push_cast
    ring
  rw [value_real hc (by intro i;positivity) he,selected_gridTerm,sideMasses,sideMass,
    ite_eq_left (show (k:ℤ) ≤ (plus k (t,l)).2 by simp [plus]),show (plus k (t,l)).1 = t from rfl,selected_sides]
  ring

omit [NeZero D] in
theorem selected_minus_term (_H : Eligible Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (U.T) s (U.A) (2*k) a b) c)
    (t : ↥(U.T)) (l : ℕ) :
    selected_gridTerm U W k a b (minus U.reflect k (t,l)) =
      (-1:ℝ)^δ * aggregate W t.val * (value c (-↑(2*k:ℕ)-(l+t.val)):ℝ) := by
  let i := minus U.reflect k (t,l)
  have ht := (U.pos _ t.property).1
  have he : ((-↑(2*k:ℕ)-(l+t.val):ℚ):ℝ) = atom i - k := by
    simp only [i,atom,minus]
    push_cast
    ring
  have hp (j : Pole (2*k)) : -(↑(2*k:ℕ):ℚ)-(l+t.val)+j.val ≠ 0 := by
    have h : (j.val:ℚ) ≤ ↑(2*k:ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [Nat.cast_nonneg (α := ℚ) l]
  have hi : i.2 < -(k:ℤ) := by unfold i minus;dsimp;omega
  have hv : (selected_sides U W i.1).2 = (-1:ℝ)^δ * aggregate W t.val := by
    change (-1:ℝ)^δ * aggregate W (1-(1-t.val)) = _
    rw [sub_sub_cancel]
  rw [value_real hc hp he,selected_gridTerm,sideMasses,sideMass,
    ite_eq_right (show ¬(k:ℤ) ≤ i.2 by omega),ite_eq_left hi,hv]
  ring

theorem selected_sum_term (H : Eligible Q U f) (W : Coeffs Q f δ s)
    (hc : Expands (topPoly (U.T) s (U.A) (2*k) a b) c)
    (hs : Summable (selected_gridTerm U W k a b))
    (hh : ∀ j, ord j = 1 → ∑ i, symPair δ c i j = 0) :
    ∑' i, selected_gridTerm U W k a b i = ∑ i, (W.w i:ℝ) * linearForm f (W.x i) (symPair δ c) := by
  have hz (i : Atom (U.T)) (h : -(k:ℤ) ≤ i.2) (h' : i.2 < (k:ℤ)) :
      selected_gridTerm U W k a b i = 0 := by
    simp [selected_gridTerm,sideMasses,sideMass,not_le.mpr h',not_lt.mpr h]
  have h := both_limit U.reflect k hz hs
  apply tendsto_nhds_unique _ (GrowingPeriod.Selected.selected_collect H W (symPair δ c) hh)
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  unfold selected_gridPrefix
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [GrowingPeriod.Selected.selected_plus_term H W hc,GrowingPeriod.Selected.selected_minus_term H W hc,symPair_value,
    Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]
  ring

end

open Matrix Real

theorem selected_side_integral (H : Eligible Q U f) (W : Coeffs Q f δ s) (he : Even s)
    (hδ : δ ≤ 1) (hn : ¬Matches f δ)
    (hk : 0 < k) (hd : 2*k*(U.T).card+2*m+1 ≤ 2*k*s) :
    whole (sideMinor (selected_sides U W) s (U.A) k m) := by
  have hp := U.pos
  have hr := U.reflect
  obtain ⟨t,_⟩ := selected_leading_discrepancy H W hn
  let T := U.T
  let w := sideMasses (selected_sides U W) s (U.A) k
  let d := T.min' ⟨_,t.property⟩
  have hb : (0:ℝ) < d := by exact_mod_cast (hp d (T.min'_mem _)).1
  have hb' (u : ↥T) : (d:ℝ) ≤ u.val := by unfold d; exact_mod_cast T.min'_le _ u.property
  have hsum : Moments w atom (m+m) :=
    side_moments hp hr he hk _ hb hb' (by omega)
  have hdet := gram_det (realBasis_monic k (2*k)) (realBasis_degree k (2*k)) hsum
  unfold sideMinor
  rw [rescale_det,← hdet,← rescale_det]
  apply whole_det
  intro i j
  obtain ⟨c,hc,hi⟩ := selected_expansion U (show 0 < 2*k by omega)
    (show 2*k*(U.T).card+i.val+j.val < 2*k*s by omega)
  have hs : Summable (selected_gridTerm U W k i.val j.val) :=
    (gram_term (realBasis_degree k (2*k)) hsum i j).summable.div_const _
  have hh (r : Fin s) (hr' : ord r = 1) : ∑ l, symPair δ c l r = 0 := by
    rw [pair_sum,harmonic_zero hc (by omega) r hr',mul_zero]
  have hint := selected_eliminate H W (symPair_integral δ hi)
    (symPair_zero δ (expansion_zero hc hp hr) hr) (pair_vanish δ hδ c) hh
  rw [← GrowingPeriod.Selected.selected_sum_term H W hc hs hh] at hint
  unfold selected_gridTerm at hint
  rw [tsum_div_const,← mul_div_assoc] at hint
  exact hint

theorem selected_grid_lower (F : Eligible Q U f) (hδ : δ ≤ 1) (hn : ¬Matches f δ)
    (he : Even s) {H C : ℝ}
    (hb : 64 * (1 + (U.T.card:ℝ)) ≤ H)
    (hc : H < C) (hs : H + 2*C + 100 < s)
    (hr : log (U.A) + 100*s + (s - H - 2*C)*log (H/C) < 0) :
    Q.card ≤ count f δ s + 1 := by
  by_contra! hbad
  obtain ⟨W⟩ := coeffs_exist F.positive hbad
  obtain ⟨t,ht⟩ := selected_leading_discrepancy F W hn
  have ha := U.apos
  have hb' := hb
  obtain ⟨k,m,hk,_,hd,hne,hlt⟩ := sideMinor_small U.pos U.reflect he ha hb' hc hs hr (selected_sides U W) t ht
  obtain ⟨z,hz⟩ := selected_side_integral F W he hδ hn hk hd
  rw [← hz,← Int.cast_abs] at hlt
  have hu : |z| < 1 := by exact_mod_cast hlt
  have := abs_lt.mp hu
  exact hne (by rw [← hz,show z = 0 by omega,Int.cast_zero])

theorem selected_even_extension {Q : Finset ℕ} {U : Selection} (F : Eligible Q U f) (hδ : δ ≤ 1)
    (hn : ¬Matches f δ) (h1 : 1 ≤ s) {H C : ℝ}
    (hb : 64 * (1 + (U.T.card:ℝ)) ≤ H) (hc : H < C)
    (hs : H+2*C+100 < s)
    (hr : log (U.A) + 200*s + (s - H - 2*C)*log (H/C) < 0) :
    Q.card ≤ count f δ s + 2 := by
  let t := s+s%2
  have he : Even t := Nat.even_iff.mpr (by unfold t;omega)
  have ht : t ≤ s+1 := by unfold t;omega
  have hst : (s:ℝ) ≤ t := by exact_mod_cast (show s ≤ t by unfold t;omega)
  have hts : (t:ℝ) ≤ 2*s := by exact_mod_cast (show t ≤ 2*s by omega)
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hb
  have hp := hh.trans hc
  have hl := log_neg (div_pos hh hp) ((div_lt_one hp).mpr hc)
  have hh' : log (U.A) + 100*t + (t-H-2*C)*log (H/C) < 0 := by
    linarith [mul_le_mul_of_nonpos_right hst hl.le]
  have := selected_grid_lower F hδ hn he hb hc (hs.trans_le hst) hh'
  have := extend_count f δ s t ht
  omega

end GrowingPeriod.Selected
