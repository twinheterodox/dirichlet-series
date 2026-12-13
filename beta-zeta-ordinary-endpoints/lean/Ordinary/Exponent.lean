module

public import Ordinary.Regular

@[expose] public noncomputable section
namespace Ordinary
open Complex Real MvPolynomial

theorem pi_period : (π:ℂ) ∈ periods := by
  have ha := path_period 0 (pureWord 1)
  rw [pure_integral 0 1 (by constructor <;> norm_num)] at ha
  have h := periods.mul_mem (periods.mul_mem (by norm_num : (2:ℂ) ∈ periods)
    (imaginary_mem periods)) ha
  convert! h using 1
  simp [moment,turn,tau]
  linear_combination π * I_sq

theorem difference_period (n : ℕ) : difference n ∈ periods := by
  rw [← (winding n).2.2]
  exact periods.sum_mem (fun m _ => periods.mul_mem (rat_mem periods _)
    (path_period m (mixedWord n)))

theorem entry_period (n : ℕ) : values n ∈ periods := by
  cases n with
  | zero => exact pi_period
  | succ j => exact entry_mem periods pi_period j (difference_period j)

theorem catalan (hi : Irrational (beta 2)) (ha : Approximation) : mu (beta 2) = 2 := by
  apply ha _ _ hi
  simpa [values,entry] using entry_period 2

abbrev AlgR := ↥(algebraicClosure ℚ ℝ)

def embed : AlgR →+* AlgC :=
  (Complex.ofRealHom.comp (algebraicClosure ℚ ℝ).val.toRingHom).codRestrict
    (algebraicClosure ℚ ℂ) (fun x =>
      (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mpr x.property)

theorem real_independent (h : SectionThree) : AlgebraicIndependent AlgR entry :=
  AlgebraicIndependent.of_ringHom_of_comp_eq embed Complex.ofRealHom (independent h)
    embed.injective rfl

theorem poly_period {n : ℕ} (σ : Fin n → ℕ) (p : MvPolynomial (Fin n) AlgR) :
    ((aeval (entry ∘ σ) p : ℝ):ℂ) ∈ periods := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact periods.algebraMap_mem (embed a)
  | add p q hp hq => rw [map_add,ofReal_add]; exact periods.add_mem hp hq
  | mul_X p i hp => rw [map_mul,aeval_X,ofReal_mul]; exact periods.mul_mem hp (entry_period (σ i))

theorem rational (h : SectionThree) (ha : Approximation) {n : ℕ}
    (σ : Fin n → ℕ) (hs : Function.Injective σ)
    (A B : MvPolynomial (Fin n) AlgR) (hb : B ≠ 0) (hn : ∀ c : AlgR, A ≠ C c * B) :
    aeval (entry ∘ σ) B ≠ 0 ∧
    Transcendental ℚ (aeval (entry ∘ σ) A / aeval (entry ∘ σ) B) ∧
    mu (aeval (entry ∘ σ) A / aeval (entry ∘ σ) B) = 2 := by
  let f : MvPolynomial (Fin n) AlgR →ₐ[AlgR] ℝ := aeval (entry ∘ σ)
  have hi : Function.Injective f := (real_independent h).comp σ hs
  have hB : f B ≠ 0 := fun hz => hb (hi (hz.trans (map_zero f).symm))
  have ht : Transcendental ℚ (f A / f B) := by
    intro he
    let c : AlgR := ⟨f A / f B,mem_algebraicClosure_iff.mpr he⟩
    apply hn c
    apply hi
    rw [map_mul]
    have hc : f (C c) = (algebraMap AlgR ℝ) c := aeval_C _ c
    rw [hc]
    change f A = (f A / f B) * f B
    exact (div_mul_cancel₀ _ hB).symm
  refine ⟨hB,ht,ha _ ?_ ht.irrational⟩
  rw [ofReal_div]
  exact periods.div_mem (poly_period σ A) (poly_period σ B)

theorem ratio (h : SectionThree) (ha : Approximation) :
    Transcendental ℚ (beta 2 / zeta 3) ∧ mu (beta 2 / zeta 3) = 2 := by
  let σ : Fin 2 → ℕ := fun i => i.val + 2
  have hs : Function.Injective σ := fun _ _ he => Fin.ext (Nat.add_right_cancel he)
  have hn : ∀ c : AlgR, (X 0 : MvPolynomial (Fin 2) AlgR) ≠ C c * X 1 := by
    intro c he
    have e := congrArg (aeval (fun i : Fin 2 => if i = 0 then (1:AlgR) else 0)) he
    simp at e
  have e := (rational h ha σ hs (X 0) (X 1) (X_ne_zero _) hn).2
  rw [aeval_X,aeval_X] at e
  have h2 : entry (σ 0) = beta 2 := by change entry 2 = _; simp [entry]
  have h3 : entry (σ 1) = zeta 3 := by change entry 3 = _; simp [entry,Nat.even_iff]
  simpa only [Function.comp_apply,h2,h3] using e

end Ordinary
