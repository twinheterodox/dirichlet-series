module

/- Adapted from beta-4-22-irrationality, Beta22/Analytic/RootBasisAlg.lean (Apache-2.0). See NOTICE for credits and licenses.
Ported to Lean 4.36 and the fourth-derivative determinant for the interval 6 through 38. -/
public import Beta38.Analytic.CoreOutline

@[expose] public section

noncomputable section

namespace Beta38.Analytic.CO

open Complex Polynomial

section RootMeasure

variable {ι : Type} [Fintype ι]

def EtM (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) : ℝ[X] :=
  (X - C (Mr n ^ 2)) ^ fillDeg w n j * ∏ l, quadF ((Mr n : ℂ) ^ 2 * ξ l) ^ mult w n j l

theorem Et_eq (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) :
    Et ξ w n j = C (1 / ((2 * j).factorial : ℝ)) * EtM ξ w n j := by
  simp only [Et, EtM, mul_assoc]

omit [Fintype ι] in
theorem mult_le (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l) (n j : ℕ) (l : ι) :
    (mult w n j l : ℝ) ≤ (j : ℝ) * w ((j : ℝ) / Mr n) l / 2 :=
  Nat.floor_le (by have := hw ((j : ℝ) / Mr n) l; positivity)

omit [Fintype ι] in
theorem lt_mult_add_one (w : ℝ → ι → ℝ) (n j : ℕ) (l : ι) :
    (j : ℝ) * w ((j : ℝ) / Mr n) l / 2 < (mult w n j l : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem two_sum_mult_le (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l) (hw1 : ∀ s, ∑ l, w s l = 1)
    (n j : ℕ) : 2 * ∑ l, mult w n j l ≤ j := by
  have h : ((2 * ∑ l, mult w n j l : ℕ) : ℝ) ≤ (j : ℝ) := by
    push_cast
    have := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => mult_le w hw n j l)
    rw [← Finset.sum_div, ← Finset.mul_sum, hw1] at this
    linarith
  exact_mod_cast h

theorem fillDeg_add (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l) (hw1 : ∀ s, ∑ l, w s l = 1)
    (n j : ℕ) : fillDeg w n j + 2 * ∑ l, mult w n j l = j :=
  Nat.sub_add_cancel (two_sum_mult_le w hw hw1 n j)

theorem fillDeg_le (w : ℝ → ι → ℝ) (hw1 : ∀ s, ∑ l, w s l = 1) (n j : ℕ) :
    fillDeg w n j ≤ 2 * Fintype.card ι := by
  have h : (j : ℝ) < ((2 * ∑ l, mult w n j l + 2 * Fintype.card ι : ℕ) : ℝ) + 1 := by
    push_cast
    rcases isEmpty_or_nonempty ι with hι | hι
    · have := hw1 0
      simp at this
    · have h2 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        (fun l (_ : l ∈ Finset.univ) => lt_mult_add_one w n j l)
      rw [← Finset.sum_div, ← Finset.mul_sum, hw1, Finset.sum_add_distrib] at h2
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
      nlinarith
  have h' : j ≤ 2 * ∑ l, mult w n j l + 2 * Fintype.card ι := by
    have : (j : ℝ) < ((2 * ∑ l, mult w n j l + 2 * Fintype.card ι + 1 : ℕ) : ℝ) := by
      push_cast at h ⊢; linarith
    have := (Nat.cast_lt (α := ℝ)).mp this
    omega
  unfold fillDeg
  omega

theorem quadF_monic (a : ℂ) : (quadF a).Monic := by
  unfold quadF
  monicity!

theorem quadF_natDegree (a : ℂ) : (quadF a).natDegree = 2 := by
  unfold quadF
  compute_degree!

theorem EtM_monic (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) : (EtM ξ w n j).Monic := by
  unfold EtM
  refine Monic.mul ((monic_X_sub_C _).pow _) ?_
  exact monic_prod_of_monic _ _ (fun l _ => (quadF_monic _).pow _)

theorem EtM_natDegree (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l)
    (hw1 : ∀ s, ∑ l, w s l = 1) (n j : ℕ) : (EtM ξ w n j).natDegree = j := by
  unfold EtM
  rw [Monic.natDegree_mul ((monic_X_sub_C _).pow _)
      (monic_prod_of_monic _ _ (fun l _ => (quadF_monic _).pow _)),
    natDegree_prod_of_monic _ _ (fun l _ => (quadF_monic _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, quadF_natDegree]
  have h := fillDeg_add w hw hw1 n j
  rw [Finset.mul_sum] at h
  conv_rhs => rw [← h]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem Et_natDegree (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (hw : ∀ s l, 0 ≤ w s l)
    (hw1 : ∀ s, ∑ l, w s l = 1) (n j : ℕ) : (Et ξ w n j).natDegree = j := by
  rw [Et_eq, natDegree_C_mul (by positivity), EtM_natDegree ξ w hw hw1]

theorem etNatDegree : EtNatDegreeStmt := by
  intro ι _ ξ w hw hw1 n j
  exact Et_natDegree ξ w hw hw1 n j

def LinProd (R : ℝ) (p : ℂ[X]) : Prop :=
  ∃ S : Multiset ℂ, (∀ z ∈ S, ‖z‖ ≤ R) ∧ p = (S.map fun z => X - C z).prod

theorem LinProd.one (R : ℝ) : LinProd R 1 := ⟨0, by simp, by simp⟩

theorem LinProd.X_sub_C {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : LinProd R (X - C z) :=
  ⟨{z}, by simpa using hz, by simp⟩

theorem LinProd.mul {R : ℝ} {p q : ℂ[X]} (hp : LinProd R p) (hq : LinProd R q) :
    LinProd R (p * q) := by
  obtain ⟨S, hS, rfl⟩ := hp
  obtain ⟨T, hT, rfl⟩ := hq
  refine ⟨S + T, fun z hz => ?_, by simp [Multiset.map_add, Multiset.prod_add]⟩
  rcases Multiset.mem_add.mp hz with h | h
  · exact hS z h
  · exact hT z h

theorem LinProd.pow {R : ℝ} {p : ℂ[X]} (hp : LinProd R p) (k : ℕ) : LinProd R (p ^ k) := by
  induction k with
  | zero => simpa using LinProd.one R
  | succ k ih => rw [pow_succ]; exact ih.mul hp

theorem LinProd.prod {R : ℝ} {κ : Type*} (s : Finset κ) (f : κ → ℂ[X])
    (hf : ∀ i ∈ s, LinProd R (f i)) : LinProd R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (LinProd R) (fun _ _ => LinProd.mul) (LinProd.one R) hf

theorem map_quadF (a : ℂ) :
    (quadF a).map (algebraMap ℝ ℂ) = (X - C a) * (X - C ((starRingEnd ℂ) a)) := by
  have h1 : ((2 * a.re : ℝ) : ℂ) = a + (starRingEnd ℂ) a := by
    rw [Complex.add_conj]
  have h2 : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * (starRingEnd ℂ) a := by
    rw [Complex.mul_conj']; push_cast; ring
  simp only [quadF, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  rw [h1, h2, C_add, C_mul]
  ring

theorem norm_le_of_mem_sum {ξ : ι → ℂ} (l : ι) : ‖ξ l‖ ≤ ∑ l, ‖ξ l‖ :=
  Finset.single_le_sum (f := fun l => ‖ξ l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)

theorem EtM_linProd (ξ : ι → ℂ) (w : ℝ → ι → ℝ) (n j : ℕ) (hn : 1 ≤ n) :
    LinProd ((Nn n : ℝ) ^ 2 * (1 + ∑ l, ‖ξ l‖)) ((EtM ξ w n j).map (algebraMap ℝ ℂ)) := by
  have hM0 : 0 ≤ Mr n := by unfold Mr; positivity
  have hMN : Mr n ^ 2 ≤ (Nn n : ℝ) ^ 2 := by
    unfold Mr Nn; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hS : 0 ≤ ∑ l, ‖ξ l‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hN0 : (0 : ℝ) ≤ (Nn n : ℝ) ^ 2 := by positivity
  unfold EtM
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
  refine LinProd.mul (LinProd.pow ?_ _) (LinProd.prod _ _ fun l _ => ?_)
  · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine LinProd.X_sub_C ?_
    rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · rw [Polynomial.map_pow, map_quadF]
    have hb : ‖(Mr n : ℂ) ^ 2 * ξ l‖ ≤ (Nn n : ℝ) ^ 2 * (1 + ∑ l, ‖ξ l‖) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM0]
      have := norm_le_of_mem_sum (ξ := ξ) l
      have h3 : ‖ξ l‖ ≤ 1 + ∑ l, ‖ξ l‖ := by linarith
      exact mul_le_mul hMN h3 (norm_nonneg _) hN0
    refine LinProd.pow (LinProd.mul (LinProd.X_sub_C hb) (LinProd.X_sub_C ?_)) _
    rwa [Complex.norm_conj]

end RootMeasure

end Beta38.Analytic.CO
