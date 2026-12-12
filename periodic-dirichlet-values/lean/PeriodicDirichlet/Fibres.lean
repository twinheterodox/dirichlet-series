module

public import PeriodicDirichlet.Primes

@[expose] public section
namespace PeriodicDirichlet
open Finset
variable {D n b : ℕ} [NeZero D]

def part (D b : ℕ) := Nat.lcm D b / D

theorem part_eq (D b : ℕ) : D * part D b = Nat.lcm D b :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)

theorem part_dvd (h : b ∣ D*n) : part D b ∣ n := by
  apply Nat.dvd_of_mul_dvd_mul_left (NeZero.pos D)
  rw [part_eq]
  exact Nat.lcm_dvd (dvd_mul_right _ _) h

def fibre (D n : ℕ) := (D*n).divisors.filter fun b ↦ part D b = n

theorem fibre_mem (hn : 0 < n) : b ∈ fibre D n ↔ part D b = n := by
  have hd := NeZero.pos D
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,by positivity⟩,h⟩⟩
  rw [← h,part_eq]
  exact Nat.dvd_lcm_right ..

/-- Group the divisors of Dn by their least common multiple with D. -/
theorem fibre_total (hn : 0 < n) :
    ∑ m ∈ n.divisors, ∑ b ∈ fibre D m, b.totient = D*n := by
  have hmap : ∀ b ∈ (D*n).divisors, part D b ∈ n.divisors :=
    fun _ h ↦ Nat.mem_divisors.mpr ⟨part_dvd (Nat.dvd_of_mem_divisors h),hn.ne'⟩
  rw [← Nat.sum_totient (D*n),← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun m hm ↦ ?_
  have he : fibre D m = ((D*n).divisors.filter fun b ↦ part D b = m) := by
    ext b
    rw [fibre_mem (Nat.pos_of_mem_divisors hm),mem_filter]
    refine ⟨fun h ↦ ⟨?_,h⟩,And.right⟩
    have hd := NeZero.pos D
    refine Nat.mem_divisors.mpr ⟨?_,by positivity⟩
    have ht := Nat.mul_dvd_mul_left D (Nat.dvd_of_mem_divisors hm)
    rw [← h,part_eq] at ht
    exact (Nat.dvd_lcm_right ..).trans ht
  rw [he]

theorem fibre_sum (D : ℕ) [NeZero D] {n : ℕ} (hn : 0 < n) :
    ∑ b ∈ fibre D n, b.totient = D*n.totient := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht := fibre_total (D := D) hn
    have he : ∑ m ∈ n.divisors, D*m.totient = D*n := by rw [← mul_sum,Nat.sum_totient]
    have hm := Nat.mem_divisors_self n hn.ne'
    rw [← add_sum_erase _ _ hm] at ht he
    have hs : (∑ m ∈ n.divisors.erase n, ∑ b ∈ fibre D m, b.totient) =
        ∑ m ∈ n.divisors.erase n, D*m.totient := by
      refine sum_congr rfl fun m hm ↦ ?_
      obtain ⟨h,h'⟩ := mem_erase.mp hm
      exact ih m (lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h')) h)
        (Nat.pos_of_mem_divisors h')
    rw [hs] at ht
    omega

end PeriodicDirichlet
