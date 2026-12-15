module

public import PeriodicDirichlet.Weights
public import PeriodicDirichlet.Pair

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {D q n : ℕ} [NeZero D] {f : ZMod D → ℚ} {Q U : Finset ℕ}

/-- Q indexes the free weights and U the reduced denominators. -/
structure Family (Q U : Finset ℕ) (f : ZMod D → ℚ) : Prop where
  positive : ∀ q ∈ Q, 0 < q
  divides : ∀ q ∈ Q, D ∣ q
  large : ∀ b ∈ U, 1 < b
  cover : ∀ q ∈ Q, ∀ a : ℕ, 0 < a → a < q → f a ≠ 0 → (a:ℚ)/q ∈ fractions U

omit [NeZero D] in
theorem Family.pos (h : Family Q U f) (t : ℚ) (ht : t ∈ fractions U) :
    0 < t ∧ t < 1 := by
  obtain ⟨b,hb,ht⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,hc,rfl⟩ := mem_row.mp ht
  have hp := h.large b hb
  have ha' : 0 < a := by
    by_contra! hn
    simp [show a = 0 by omega] at hc
    omega
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩

omit [NeZero D] in
theorem Family.reflect (h : Family Q U f) (t : ℚ) (ht : t ∈ fractions U) :
    1-t ∈ fractions U := by
  have hp := (h.pos t ht).1
  obtain ⟨b,hb,ht⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,hc,rfl⟩ := mem_row.mp ht
  have hb' := h.large b hb
  have ha' : 0 < a := by
    by_contra! hn
    simp [show a = 0 by omega] at hp
  refine mem_biUnion.mpr ⟨b,hb,mem_row.mpr ⟨b-a,by omega,
    (Nat.coprime_self_sub_right ha.le).mpr hc,?_⟩⟩
  rw [Nat.cast_sub ha.le]
  field_simp

def sample (q l : ℕ) : ℚ := ((l:ℚ)+1)/q

theorem sample_shift (hp : 0 < q) (i l : ℕ) :
    sample q (i*q+l) = (i:ℚ) + sample q l := by
  unfold sample
  push_cast
  field_simp
  ring

omit [NeZero D] in
theorem Family.cast_zero (h : Family Q U f) (hq : q ∈ Q) : (q:ZMod D) = 0 :=
  (ZMod.natCast_eq_zero_iff ..).mpr (h.divides q hq)

omit [NeZero D] in
theorem Family.shift (h : Family Q U f) (hq : q ∈ Q) (i l : ℕ) :
    f (↑(i*q+l:ℕ)+1) = f (l+1) := by simp [h.cast_zero hq]

omit [NeZero D] in
theorem Family.decompose (h : Family Q U f) (hq : q ∈ Q) {l : ℕ} (hl : l < n*q)
    (hf : f (l+1) ≠ 0) :
    (∃ t ∈ fractions U, ∃ r < n, sample q l = (r:ℚ) + t) ∨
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

end PeriodicDirichlet
