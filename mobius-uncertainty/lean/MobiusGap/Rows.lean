module
public import MobiusGap.Boolean
public import MobiusGap.Grouping
@[expose] public section

/-! A second cube disjoint from the squarefree pairs. At any index n > 1
where the output is nonzero, use the row at n² if possible. Otherwise
subtract the row at n from it. Every surviving input divisor of n² fails
to divide n, so it cannot be squarefree. -/
noncomputable section
open Finset
namespace MobiusGap

def num (S : Finset ℕ) := ∏ p ∈ S, p

def Good (m : ℕ) (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ p.Coprime m

variable {m n : ℕ} {P S : Finset ℕ} {f g u v : ℕ → ℂ}

theorem Good.subset (h : Good m P) (hs : S ⊆ P) : Good m S :=
  fun _ hp => h _ (hs hp)

theorem Good.factors (h : Good m S) : (num S).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (h p hp).1)

theorem Good.sf (h : Good m S) : Squarefree (num S) := by
  have hf := Nat.squarefree_prod_primeFactors (num S)
  rw [h.factors] at hf
  exact hf

theorem Good.cop (h : Good m S) : (num S).Coprime m :=
  Nat.coprime_prod_left_iff.mpr fun p hp => (h p hp).2

theorem Good.cube (h : Good m S) (g : ℕ → ℂ) :
    ∑ d ∈ (num S).divisors, g d = ∑ T ∈ S.powerset, g (num T) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree h.sf,
    Nat.sum_divisors_filter_squarefree h.sf.ne_zero, Nat.factors_eq]
  change ∑ T ∈ (num S).primeFactors.powerset, g T.val.prod = _
  rw [h.factors]
  apply sum_congr rfl
  intro T _
  rw [T.prod_val]
  rfl

def Row (m : ℕ) (u v : ℕ → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → r.Coprime m → v r = ∑ d ∈ r.divisors, u d

theorem Row.pair (h : Row m u v) (hP : Good m P) :
    SubsetPair P (fun S => u (num S)) (fun S => v (num S)) := by
  intro S hs
  have hg := hP.subset hs
  exact (h _ hg.sf.ne_zero.bot_lt hg.cop).trans (hg.cube _)

def sliceSum (g : ℕ → ℂ) (m r : ℕ) := ∑ d ∈ m.divisors, g (d*r)

theorem Pair.row (h : Pair f g) (hm : 0 < m) :
    Row m (sliceSum g m) (fun r => f (m*r)) := by
  intro r hr hc
  change f (m*r) = _
  rw [h _ (Nat.mul_pos hm hr),hc.symm.divisors_mul,sum_map]
  change ∑ p ∈ (m.divisors ×ˢ r.divisors).attach, g (p.val.1 * p.val.2) = _
  rw [sum_attach (f := fun p : ℕ × ℕ => g (p.1*p.2)),sum_product,sum_comm]
  rfl

def LiftSupport (m : ℕ) (u g : ℕ → ℂ) (K : ℕ → Prop) : Prop :=
  ∀ r : ℕ, 0 < r → r.Coprime m → u r ≠ 0 →
    ∃ d ∈ m.divisors, g (d*r) ≠ 0 ∧ K (d*r)

theorem support_sum (g : ℕ → ℂ) (m : ℕ) :
    LiftSupport m (sliceSum g m) g (fun _ => True) := by
  intro r _ _ h
  obtain ⟨d,hd,hg⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨d,hd,hg,trivial⟩

theorem Pair.extra (h : Pair f g) (hn : 1 < n) (hf : f n ≠ 0) :
    ∃ u v, Row (n^2) u v ∧ u 1 ≠ 0 ∧
      ((LiftSupport (n^2) u g (fun _ => True) ∧ LiftSupport (n^2) v f (fun k => ¬Squarefree k)) ∨
       (LiftSupport (n^2) u g (fun k => ¬Squarefree k) ∧ LiftSupport (n^2) v f (fun _ => True))) := by
  have pos : 0 < n := by omega
  have h₂ := pow_pos pos 2
  have hrow := h.row h₂
  have h₁ : sliceSum g (n^2) 1 = f (n^2) := by simp [sliceSum,h _ h₂]
  have hdiv : n ∣ n^2 := dvd_pow_self _ two_ne_zero
  by_cases hh : f (n^2) = 0
  · refine ⟨fun r => sliceSum g (n^2) r - sliceSum g n r,fun r => f (n^2*r)-f (n*r),?_,?_,Or.inr ⟨?_,?_⟩⟩
    · intro r hr hc
      rw [sum_sub_distrib]
      exact congrArg₂ (· - ·) (hrow r hr hc)
        (h.row pos r hr (hc.coprime_dvd_right hdiv))
    · have eq : sliceSum g n 1 = f n := by simp [sliceSum,h _ pos]
      simpa [h₁,hh,eq] using hf
    · intro r _ _ hne
      have sub := Nat.divisors_subset_of_dvd h₂.ne' hdiv
      change (∑ d ∈ (n^2).divisors, g (d*r)) - (∑ d ∈ n.divisors, g (d*r)) ≠ 0 at hne
      rw [← sum_sdiff_eq_sub sub] at hne
      obtain ⟨d,hd,hg⟩ := exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hm,hnot⟩ := mem_sdiff.mp hd
      refine ⟨d,hm,hg,fun hs => hnot (Nat.mem_divisors.mpr ⟨?_,pos.ne'⟩)⟩
      exact ((hs.squarefree_of_dvd (dvd_mul_right d r)).dvd_pow_iff_dvd two_ne_zero).mp
        (Nat.mem_divisors.mp hm).1
    · intro r _ _ hne
      by_cases hc : f (n^2*r) = 0
      · exact ⟨n,Nat.mem_divisors.mpr ⟨hdiv,h₂.ne'⟩,fun e => hne (by simp [hc,e]),trivial⟩
      · exact ⟨n^2,Nat.mem_divisors.mpr ⟨dvd_rfl,h₂.ne'⟩,hc,trivial⟩
  · refine ⟨_,_,hrow,by rwa [h₁],Or.inl ⟨support_sum g _,?_⟩⟩
    intro r _ _ hne
    refine ⟨n^2,Nat.mem_divisors.mpr ⟨dvd_rfl,h₂.ne'⟩,hne,fun hs => ?_⟩
    have isunit := hs n (by rw [← sq]; exact dvd_mul_right _ _)
    exact hn.ne' (Nat.isUnit_iff.mp isunit)

end MobiusGap
