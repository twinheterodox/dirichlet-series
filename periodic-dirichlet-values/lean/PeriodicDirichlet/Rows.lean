module

public import PeriodicDirichlet.Fibres
public import PeriodicDirichlet.Family

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {D a q n : ℕ} [NeZero D] {f : ZMod D → ℚ} {P : Primes} {u : Bool}

/-- If u is true we keep just the multiples of D. -/
def layer (D : ℕ) (u : Bool) (n : ℕ) : Finset ℕ := if u then {D*n} else fibre D n
def localPrimes (D : ℕ) (u : Bool) : Primes := if u then ∅ else primesOf D
def factorD (D : ℕ) (u : Bool) : ℝ := if u then D.totient else D

theorem factorD_pos (D : ℕ) [NeZero D] (u : Bool) : 0 < factorD D u := by
  have hd := NeZero.pos D
  have ht := Nat.totient_pos.mpr hd
  unfold factorD
  split_ifs <;> positivity

omit [NeZero D] in
theorem layer_le {b : ℕ} (h : b ∈ layer D u n) : b ∣ D*n := by
  cases u
  · exact Nat.dvd_of_mem_divisors (mem_filter.mp h).1
  · simp [layer] at h
    rw [h]

theorem layer_cost (hp : Disjoint P (primesOf D)) (u : Bool) (hn : 0 < n) :
    ∑ b ∈ layer D u n, (b.totient:ℝ) ≤
      factorD D u * (n / boost P n / boost (localPrimes D u) n) := by
  cases u
  · have hd := NeZero.pos D
    have he : ∑ b ∈ fibre D n, (b.totient:ℝ) = (D:ℝ)*n.totient := by
      exact_mod_cast fibre_sum D hn
    simp only [layer,Bool.false_eq_true,ite_false,factorD,localPrimes,he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (boost_pos _ _),le_div_iff₀ (boost_pos _ _),mul_assoc,mul_comm (boost _ _),
      ← boost_union hp]
    exact boost_any _ hn
  · simpa [layer,factorD,localPrimes,boost,mul_div_assoc] using unit_cost hp hn

theorem reduced_row (hq : D ∣ q) (ha : 0 < a) (haq : a < q) (hf : f a ≠ 0)
    (hu : u = true → OnUnits f) :
    ∃ b, 1 < b ∧ b ∣ q ∧ b ∈ layer D u (part D b) ∧ (a:ℚ)/q ∈ row b := by
  let d := q.gcd a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a (by omega)
  have hqa : d ∣ q := Nat.gcd_dvd_left ..
  have haa : d ∣ a := Nat.gcd_dvd_right ..
  have he : q/d*d = q := Nat.div_mul_cancel hqa
  have he' : a/d*d = a := Nat.div_mul_cancel haa
  have hi : a/d < q/d := lt_of_mul_lt_mul_right (by rwa [he,he']) (Nat.zero_le d)
  have hb := Nat.div_pos (Nat.le_of_dvd ha haa) hd
  refine ⟨q/d,by omega,Nat.div_dvd_of_dvd hqa,?_,mem_row.mpr
    ⟨a/d,hi,Nat.coprime_div_gcd_div_gcd hd,?_⟩⟩
  · cases u
    · have hp : 0 < part D (q/d) := by
        rw [part]
        apply Nat.div_pos _ (NeZero.pos D)
        exact Nat.le_of_dvd (Nat.lcm_pos (NeZero.pos D) (by omega)) (Nat.dvd_lcm_left ..)
      exact (fibre_mem hp).mpr rfl
    · have hu' : IsUnit (a:ZMod D) := by by_contra h;exact hf (hu rfl _ h)
      have hc : Nat.Coprime D d := ((ZMod.isUnit_iff_coprime ..).mp hu').symm.of_dvd_right haa
      have hh : D ∣ q/d := hc.dvd_mul_right.mp (by rw [he];exact hq)
      simp only [layer,ite_true,mem_singleton,part_eq]
      exact Nat.dvd_antisymm (Nat.dvd_lcm_right ..) (Nat.lcm_dvd hh dvd_rfl)
  · have h1 : (↑(a/d):ℚ)*d = a := by exact_mod_cast he'
    have h2 : (↑(q/d):ℚ)*d = q := by exact_mod_cast he
    exact (mul_div_mul_right (↑(a/d):ℚ) (↑(q/d):ℚ) (show (d:ℚ) ≠ 0 by positivity)).symm.trans
      (by rw [h1,h2])

end PeriodicDirichlet
