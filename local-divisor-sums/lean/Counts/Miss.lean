module
public import Counts.Supply

/- Adapted from twinheterodox, Mersenne digits and carries, Carries.Miss,
   revision 2651d7943fc077c828f532efdeff18499d339cd5. -/
@[expose] public section

noncomputable section
namespace Counts
open Filter Topology Finset

namespace Pool
open scoped Classical
open Real
variable {g : Finset ℕ} {X : ℕ}

def miss (g : Finset ℕ) (m : ℕ) : ℝ := if ∃ p ∈ g, p ∣ m+1 then 0 else 1

theorem miss_eq (g : Finset ℕ) (m : ℕ) :
    miss g m = ∏ p ∈ g, (-1 * test p m + 1) := by
  unfold miss
  split
  · rename_i h
    obtain ⟨p,hp,hd⟩ := h
    exact (prod_eq_zero hp (by simp [test,hd])).symm
  rename_i h
  push Not at h
  exact (prod_eq_one (fun p hp => by simp [test,h p hp])).symm

theorem bounds (g : Finset ℕ) (m : ℕ) : 0 ≤ miss g m ∧ miss g m ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem periodic (g : Finset ℕ) : Function.Periodic (miss g) (span g) := by
  intro m
  have he (p : ℕ) (hp : p ∈ g) : p ∣ m+span g+1 ↔ p ∣ m+1 := by
    rw [show m+span g+1 = m+1+span g by omega]
    exact (Nat.dvd_add_iff_left (dvd_prod_of_mem id hp)).symm
  rw [miss_eq,miss_eq]
  exact prod_congr rfl (fun p hp => by simp only [test,he p hp])

theorem rare (hg : primeSet g) (hx : 0 < X) (hd : span g ∣ X) :
    mean X (miss g) ≤ exp (-loadSum g) := by
  rw [funext (miss_eq g), factor_mean hg hx hd (fun _ => -1), loadSum, ← sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
  · have h : (1:ℝ) ≤ p := by exact_mod_cast (hg p hp).one_le
    have h' : (1:ℝ) / p ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  simpa only [neg_one_mul] using add_one_le_exp (-(1/(p:ℝ)))

theorem incomplete (hg : primeSet g) (hx : 0 < X) :
    mean X (miss g) ≤ exp (-loadSum g) + span g/X := by
  apply (periodic_upper (periodic g) (span_pos hg) hx (fun m => (bounds _ m).1)
    (fun m => (bounds _ m).2)).trans
  rw [mul_one]
  exact add_le_add (rare hg (span_pos hg) dvd_rfl) le_rfl

end Pool

end Counts
