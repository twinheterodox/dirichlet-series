module

public import AsymptoticBeta.Minor

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Filter Finset Polynomial

variable {T : Finset ℚ} {A B : ℝ[X]} {R : ℝ → ℝ} {k : ℕ}

def sideMass (k : ℕ) (v : ↥T → ℝ × ℝ) (R : ℝ → ℝ) (i : Atom T) : ℝ :=
  (if (k:ℤ) ≤ i.2 then (v i.1).1 else if i.2 < -(k:ℤ) then (v i.1).2 else 0) * R (atom i)

def sideShift (S : TailRecurrence T k R A B) (hk : 0 < k)
    (v : ↥T → ℝ × ℝ) : Shift (sideMass k v R) atom A B where
  step := nextAtom T
  point := atom_next
  mass i := by
    simp only [sideMass, atom_next]
    change A.eval (atom i) * ((if (k:ℤ) ≤ i.2 + 1 then (v i.1).1 else
      if i.2 + 1 < -(k:ℤ) then (v i.1).2 else 0) * R (atom i+1)) = _
    by_cases ha : i.2 + 1 = (k:ℤ)
    · rw [S.enter i ha, ite_eq_right (by omega : ¬ (k:ℤ) ≤ i.2),
        ite_eq_right (by omega : ¬ i.2 < -(k:ℤ))]
      ring
    by_cases hb : i.2 + 1 = -(k:ℤ)
    · rw [S.leave i hb, ite_eq_right (by omega : ¬ (k:ℤ) ≤ i.2+1),
        ite_eq_right (by omega : ¬ i.2+1 < -(k:ℤ))]
      ring
    simp only [show ((k:ℤ) ≤ i.2+1) ↔ (k:ℤ) ≤ i.2 by omega,
      show i.2+1 < -(k:ℤ) ↔ i.2 < -(k:ℤ) by omega]
    rw [mul_left_comm, S.step, mul_left_comm]

theorem sideMismatch (S : TailRecurrence T k R A B) (hk : 0 < k)
    (hr : Companion A B R) {v : ↥T → ℝ × ℝ} {t : ↥T} (hv : (v t).1 ≠ (v t).2) :
    (sideShift S hk v).Mismatch R := by
  intro U hU
  have ht : Tendsto (fun n : ℕ ↦ atom (T := T) (t,(n:ℤ))) atTop atTop := by
    simpa [atom] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (t.val:ℝ)))
  have hb : Tendsto (fun n : ℕ ↦ atom (T := T) (t,-(n:ℤ))) atTop atBot := by
    simpa [atom] using (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atBot_add
      (tendsto_const_nhds (x := (t.val:ℝ)))
  have he : ∀ᶠ z in cofinite, z ∈ U ∧ R z ≠ 0 :=
    (eventually_mem_set.mpr hU).and (hr.mono fun _ h ↦ h.2.1)
  obtain ⟨n,hn,⟨hi,hi'⟩,hj,hj'⟩ := ((eventually_gt_atTop k).and
    (((hb.mono_right atBot_le_cofinite).eventually he).and
      ((ht.mono_right atTop_le_cofinite).eventually he))).exists
  refine ⟨(t,-(n:ℤ)),2*n,?_⟩
  have hs : (sideShift S hk v).step^[2*n] (t,-(n:ℤ)) = (t,(n:ℤ)) := by
    change (nextAtom T)^[2*n] _ = _
    rw [atom_iterate]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    omega
  dsimp only
  rw [hs]
  refine ⟨hi,hj,?_⟩
  simp only [sideMass, ite_eq_left (by omega : (k:ℤ) ≤ n),
    ite_eq_right (by omega : ¬ (k:ℤ) ≤ -(n:ℤ)),
    ite_eq_left (by omega : -(n:ℤ) < -(k:ℤ)), mul_div_cancel_right₀ _ hi', mul_div_cancel_right₀ _ hj']
  exact hv.symm

variable {s : ℕ} {c : ℝ}

/-- The signed grid supplies a nonzero Hankel determinant. -/
theorem side_nonzero (hT : ∀ t ∈ T, 0 < t ∧ t < 1) (hR : ∀ t ∈ T, 1-t ∈ T)
    (hc : c ≠ 0) (hk : 0 < k) {v : ↥T → ℝ × ℝ} {t : ↥T} (hv : (v t).1 ≠ (v t).2)
    {M : ℕ} (hm : 0 < M)
    (hs : Moments (sideMass k v (kernel T s k c)) atom (M+s+T.card+M)) :
    ∃ m ∈ Icc M (M+s+T.card),
      (hankel (moment (sideMass k v (kernel T s k c)) atom) m).det ≠ 0 := by
  have h := kernel_tails (k := k) (s := s) (c := c) hT hR
  apply (sideShift h hk v).nonzero (kernel_companion hc) (atom_separated hT)
    (kernel_regular _ _ _ _) (sideMismatch h hk (kernel_companion hc) hv) hm (by omega)
    _ _ hs
  · have := left_degree T s k
    omega
  · have := right_degree T s k
    omega

end PeriodicDirichlet
