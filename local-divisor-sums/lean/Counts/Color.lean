module
public import Counts.Tests
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
namespace Counts
open Finset
open scoped Classical

namespace Tests
open Pool

variable {l b : ℕ} (T : Tests l b)

def score (n : ℕ) := ∑ i ∈ range l, ∑ q ∈ T.part i, if q ∣ n then i else 0
def color (n : ℕ) := T.score n % l
def period (T : Tests l b) := ∏ i ∈ range l, span (T.part i)

theorem period_pos : 0 < T.period :=
  prod_pos (fun _ hi ↦ span_pos (T.prime _ (mem_range.mp hi)))

theorem periodic : Function.Periodic T.color T.period := by
  intro n
  have h : T.score (n+T.period) = T.score n := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun q hq ↦ ?_
    have hd : q ∣ T.period := (dvd_prod_of_mem id hq).trans
      (dvd_prod_of_mem (fun j ↦ span (T.part j)) hi)
    simp only [← Nat.dvd_add_iff_left hd]
  rw [color,color,h]

theorem step {i p m : ℕ} (hi : i < l) (hp : p ∈ T.part i) (hn : ¬p ∣ m) :
    T.score (p*m) = T.score m + i := by
  have hpr := T.prime i hi p hp
  have he : ∀ j ∈ range l, ∀ q ∈ T.part j,
      (if q ∣ p*m then j else 0) =
        (if q ∣ m then j else 0) + (if j = i ∧ q = p then i else 0) := by
    intro j hj q hq
    have hv := T.prime j (mem_range.mp hj) q hq
    by_cases e : q = p
    · subst q
      have ej : j = i := by
        by_contra hh
        exact disjoint_left.mp (T.sep j (mem_range.mp hj) i hi hh) hq hp
      simp [ej, hn]
    · have hne : ¬q ∣ p := fun h ↦ e ((Nat.prime_dvd_prime_iff_eq hv hpr).mp h)
      simp [hv.dvd_mul, hne, e]
  rw [score,score]
  trans ∑ j ∈ range l, ∑ q ∈ T.part j,
    ((if q ∣ m then j else 0) + (if j = i ∧ q = p then i else 0))
  · exact sum_congr rfl fun j hj ↦ sum_congr rfl (he j hj)
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [hp]
  · intro j _ hj
    simp [hj]

private theorem shift (a r l : ℕ) (hr : r < l) :
    ∃ i < l, ∀ v : ℕ, a = v + i → v % l = r := by
  refine ⟨(a + l - r) % l, Nat.mod_lt _ (by omega), fun v hv ↦ ?_⟩
  have he : r + (a + l - r) % l ≡ a [MOD l] := by
    apply ((Nat.mod_modEq _ l).add_left r).trans
    rw [Nat.add_sub_of_le (by omega : r ≤ a + l)]
    simp [Nat.ModEq]
  have hh : v ≡ r [MOD l] := (Nat.ModEq.add_right_cancel' ((a+l-r)%l)
    (he.trans (show a ≡ v + (a+l-r)%l [MOD l] from congrArg (· % l) hv))).symm
  exact Eq.trans hh (Nat.mod_eq_of_lt hr)

theorem reach {n r : ℕ} (h : T.ready n) (hr : r < l) :
    ∃ p ∈ T.allPrimes, p.Prime ∧ b < p ∧ p ∣ n ∧ T.color (n/p) = r := by
  obtain ⟨i, hi, he⟩ := shift (T.score n) r l hr
  obtain ⟨p,hp,hd,hnd⟩ := h i hi
  have hn : ¬p ∣ n/p := fun hv ↦ hnd (by
    rw [pow_two]; exact (Nat.dvd_div_iff_mul_dvd hd).mp hv)
  refine ⟨p,mem hi hp,T.prime i hi p hp,T.above i hi p hp,hd,he _ ?_⟩
  simpa only [Nat.mul_div_cancel' hd] using T.step hi hp hn

end Tests
end Counts
