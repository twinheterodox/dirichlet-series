module

public import UniformBeta.Sections

@[expose] public section
noncomputable section
namespace UniformBeta.Numeric
open PowerSeries

set_option exponentiation.threshold 2048

def CorrectAt (k : ℕ) : Prop :=
  ∀ (n x z t : ℕ) (p : Polynomial ℕ), p.natDegree ≤ 3 → p.eval 1 ≤ 264 →
    n < 67^k → x < 67^k → z < 67^k → t < 67^k →
    (packed k n x z t (p.eval B) : F) = coeff n (castPS p * products x z t)

theorem unit_digit (p : Polynomial ℕ) (hs : p.eval 1 ≤ 264) :
    p.eval B % B = p.coeff 0 := by
  simpa only [pow_zero,Nat.div_one] using unpack p (hs.trans_lt (by decide : 264 < B)) 0

theorem start_packed : CorrectAt 0 := by
  intro n x z t p _ hs hn hx hz ht
  simp only [pow_zero,Nat.lt_one_iff] at hn hx hz ht
  subst n x z t
  change ((p.eval B % B % 67 : ℕ) : F) = _
  rw [unit_digit p hs,ZMod.natCast_mod,products,pow_zero,pow_zero,pow_zero,pow_zero,
      one_mul,one_mul,one_mul,mul_one,coeff_castPS]

theorem digit_lt {k a : ℕ} (h : a < 67^(k+1)) : a/67 < 67^k :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [pow_succ] at h; exact h)

theorem shift_packed (k : ℕ) (ih : CorrectAt k) : CorrectAt (k+1) := by
  intro n x z t p hp hs hn hx hz ht
  have hi := ih (n/67) (x/67) (z/67) (t/67) (slice (small p x z t) (n%67))
    (slice_degree _ _) (slice_bound _ _) (digit_lt hn) (digit_lt hx) (digit_lt hz) (digit_lt ht)
  rw [slice_eval _ hs] at hi
  rw [packed_next,split_products,slice_step _ _ (small_degree p hp x z t)]
  exact hi

theorem packed_correct (k : ℕ) : CorrectAt k := Nat.rec start_packed shift_packed k

end UniformBeta.Numeric
