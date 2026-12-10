module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! A triangular differential chain yields independent derivative rows.
The last nonzero entry of a row can be normalized to 1. The next row then
has a pivot one column earlier, because the link there cannot be canceled
by a rational derivative. This provides the nonzero determinant needed
in a multiplicity proof adapted to a triangular system. -/

namespace EvenBeta

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {d : ℕ}

/-- Differentiation of the row multiplying a solution of the lower
bidiagonal system whose links are `a`. -/
def chainStep (D : Derivation K E E) (a : Fin d → E) (v : Fin (d + 1) → E) :
    Fin (d + 1) → E :=
  Fin.snoc (fun i ↦ D (v i.castSucc) + a i * v i.succ) (D (v (Fin.last d)))

@[simp]
theorem chainStep_castSucc (D : Derivation K E E) (a : Fin d → E) (v : Fin (d + 1) → E)
    (i : Fin d) : chainStep D a v i.castSucc = D (v i.castSucc) + a i * v i.succ := by
  simp [chainStep]

@[simp]
theorem chainStep_last (D : Derivation K E E) (a : Fin d → E) (v : Fin (d + 1) → E) :
    chainStep D a v (Fin.last d) = D (v (Fin.last d)) := by
  simp [chainStep]

theorem chainStep_add (D : Derivation K E E) (a : Fin d → E) (u v : Fin (d + 1) → E) :
    chainStep D a (u + v) = chainStep D a u + chainStep D a v := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp only [chainStep_castSucc, Pi.add_apply, map_add, mul_add]
    abel

theorem chainStep_smul (D : Derivation K E E) (a : Fin d → E) (c : E) (v : Fin (d + 1) → E) :
    chainStep D a (c • v) = c • chainStep D a v + D c • v := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [chainStep_last, Pi.smul_apply, Pi.add_apply, smul_eq_mul, D.leibniz]
    ring
  · simp only [chainStep_castSucc, Pi.smul_apply, Pi.add_apply, smul_eq_mul, D.leibniz]
    ring

private theorem exists_pivot_in_stable_submodule
    (D : Derivation K E E) (a : Fin d → E)
    (hno : ∀ i x, D x + a i ≠ 0) (V : Submodule E (Fin (d + 1) → E))
    (hstable : ∀ v ∈ V, chainStep D a v ∈ V)
    (s : Fin (d + 1) → E) (hs : s ∈ V) (htop : s (Fin.last d) ≠ 0)
    (i : Fin (d + 1)) :
    ∃ v ∈ V, v i ≠ 0 ∧ ∀ j, i < j → v j = 0 := by
  refine Fin.reverseInduction ?_ (fun k ↦ ?_) i
  · exact ⟨s, hs, htop, fun j hj ↦ (not_lt_of_ge (Fin.le_last j) hj).elim⟩
  · rintro ⟨v, hv, hvp, hvz⟩
    let u := (v k.succ)⁻¹ • v
    have hu (j : Fin (d + 1)) (hj : k.succ < j) : u j = 0 := by
      simp [u, hvz j hj]
    have hnorm : u k.succ = 1 := by simp [u, hvp]
    refine ⟨chainStep D a u, hstable u (V.smul_mem _ hv), ?_, ?_⟩
    · rw [chainStep_castSucc, hnorm, mul_one]
      exact hno k (u k.castSucc)
    · intro j hj
      refine Fin.lastCases ?_ (fun l ↦ ?_) j hj
      · intro hj
        rw [chainStep_last]
        have hle : k.succ ≤ Fin.last d := Fin.le_last _
        rcases hle.eq_or_lt with he | hlt
        · rw [← he, hnorm, D.map_one_eq_zero]
        · rw [hu _ hlt, map_zero]
      · intro hj
        rw [chainStep_castSucc]
        have hle : k.succ ≤ l.castSucc := by
          change k.val + 1 ≤ l.val
          exact Nat.succ_le_of_lt hj
        have hlt : k.succ < l.succ := by
          change k.val + 1 < l.val + 1
          exact Nat.succ_lt_succ hj
        rw [hu _ hlt, mul_zero, add_zero]
        rcases hle.eq_or_lt with he | hlt'
        · rw [← he, hnorm, D.map_one_eq_zero]
        · rw [hu _ hlt', map_zero]

/-- Any space of rows preserved by the differential operator and
containing a row with nonzero final coefficient is the whole row space. -/
theorem stable_submodule_eq_top_of_chain
    (D : Derivation K E E) (a : Fin d → E) (hno : ∀ i x, D x + a i ≠ 0)
    (V : Submodule E (Fin (d + 1) → E)) (hstable : ∀ v ∈ V, chainStep D a v ∈ V)
    (s : Fin (d + 1) → E) (hs : s ∈ V) (htop : s (Fin.last d) ≠ 0) : V = ⊤ := by
  have hp := exists_pivot_in_stable_submodule D a hno V hstable s hs htop
  have hmem (i : Fin (d + 1)) :
      ∀ v : Fin (d + 1) → E, (∀ j, i < j → v j = 0) → v ∈ V := by
    refine Fin.induction ?_ (fun k ih ↦ ?_) i
    · intro v hv
      obtain ⟨p, hpV, hp₀, hpz⟩ := hp 0
      have he : v = (v 0 / p 0) • p := by
        funext j
        by_cases hj : j = 0
        · rw [hj, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hp₀]
        · have hj' : (0 : Fin (d + 1)) < j := Fin.pos_iff_ne_zero.mpr hj
          simp [hv j hj', hpz j hj']
      rw [he]
      exact V.smul_mem _ hpV
    · intro v hv
      obtain ⟨p, hpV, hp₀, hpz⟩ := hp k.succ
      let t := (v k.succ / p k.succ) • p
      have htV : t ∈ V := V.smul_mem _ hpV
      have hz : v - t ∈ V := by
        apply ih
        intro j hj
        have hj' : k.succ ≤ j := hj
        rcases hj'.eq_or_lt with he | hlt
        · rw [← he, Pi.sub_apply, show t k.succ = v k.succ by
            simp [t, smul_eq_mul, div_mul_cancel₀ _ hp₀], sub_self]
        · simp [t, hv j hlt, hpz j hlt]
      have he : v - t + t = v := sub_add_cancel v t
      exact he ▸ V.add_mem hz htV
  exact Submodule.eq_top_iff'.mpr fun v ↦
    hmem (Fin.last d) v fun j hj ↦ (not_lt_of_ge (Fin.le_last j) hj).elim

open Function

/-- The first `d+1` successive derivatives under the row operator span
all rows. A repetition of any two successive spans would make that span
stable under the operator, so a proper span must gain dimension at every
step. -/
theorem span_chainRows_eq_top
    (D : Derivation K E E) (a : Fin d → E) (hno : ∀ i x, D x + a i ≠ 0)
    (s : Fin (d + 1) → E) (htop : s (Fin.last d) ≠ 0) :
    Submodule.span E (Set.range (fun i : Fin (d + 1) ↦ (chainStep D a)^[i.val] s)) = ⊤ := by
  let step := chainStep D a
  let W (k : ℕ) : Submodule E (Fin (d + 1) → E) :=
    Submodule.span E {v | ∃ i < k, step^[i] s = v}
  have hinc : Monotone W := by
    intro x y h
    apply Submodule.span_mono
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans_le h, rfl⟩
  have horbit (i k : ℕ) (hi : i < k) : step^[i] s ∈ W k :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hstable (k : ℕ) (he : W k = W (k + 1)) : W k = ⊤ := by
    have hs : s ∈ W k := by rw [he]; simpa using horbit 0 (k + 1) (Nat.succ_pos k)
    apply stable_submodule_eq_top_of_chain D a hno (W k) _ s hs htop
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x ⟨i, hi, rfl⟩
      change step (step^[i] s) ∈ W k
      rw [← Function.iterate_succ_apply' step i s, he]
      exact horbit (i + 1) (k + 1) (Nat.succ_lt_succ hi)
    · have hz : step 0 = 0 := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [step]
      rw [show chainStep D a 0 = step 0 by rfl, hz]
      exact (W k).zero_mem
    · intro x y _ _ hx hy
      rw [chainStep_add]
      exact (W k).add_mem hx hy
    · intro b x hx ih
      rw [chainStep_smul]
      exact (W k).add_mem ((W k).smul_mem b ih) ((W k).smul_mem (D b) hx)
  have hW : W (d + 1) = ⊤ := by
    by_contra! hne
    have hlt (k : ℕ) (hk : k < d + 1) : W k < W (k + 1) := by
      refine lt_of_le_of_ne (hinc (Nat.le_succ k)) (fun he ↦ hne ?_)
      exact top_unique ((hstable k he) ▸ hinc (Nat.le_of_lt hk))
    have hrank (k : ℕ) (hk : k ≤ d + 1) : k ≤ Module.finrank E (W k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (hlt k (by omega)))
    apply hne
    apply Submodule.eq_of_le_of_finrank_le le_top
    simpa using hrank (d + 1) le_rfl
  have he : Set.range (fun i : Fin (d + 1) ↦ step^[i.val] s) =
      {v | ∃ i < d + 1, step^[i] s = v} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  simpa only [step, he] using hW

/-- The square matrix of the first `d+1` derivative rows has nonzero
determinant. -/
theorem det_chainRows_ne_zero
    (D : Derivation K E E) (a : Fin d → E) (hno : ∀ i x, D x + a i ≠ 0)
    (s : Fin (d + 1) → E) (htop : s (Fin.last d) ≠ 0) :
    Matrix.det (fun i j : Fin (d + 1) ↦ ((chainStep D a)^[i.val] s) j) ≠ 0 := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) E :=
    fun i j ↦ ((chainStep D a)^[i.val] s) j
  have hsurj : Function.Surjective A.vecMul := (LinearMap.range_eq_top (f := A.vecMulLinear)).mp (by
    rw [range_vecMulLinear]
    exact span_chainRows_eq_top D a hno s htop)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.vecMul_surjective_iff_isUnit.mp hsurj)).ne_zero

end EvenBeta
