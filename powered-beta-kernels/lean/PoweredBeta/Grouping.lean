module

/- Adapted from telaviv/beta-irrationality v1.0, Arith/LemmaBC.lean (Apache-2.0).
   The number and orders of the differentiated terms are arbitrary. -/
public import PoweredBeta.PowerBounds

@[expose] public section
noncomputable section
namespace PoweredBeta
open Finset BetaIrr BetaIrr.Arith
open BetaIrr.PFData (Bq)
variable {p n s : ℕ} [hp : Fact p.Prime]

def piece (c : ℕ → Fin s → ℚ) (e : Fin s → ℕ) (l k : ℕ) :=
  ∑ j, c k j * ((((k:ℚ)-l+1/2)^e j)⁻¹)

def correction (n : ℕ) (c : ℕ → Fin s → ℚ) (e : Fin s → ℕ) :=
  -∑ k ∈ range (n+1), ∑ j, (-1:ℚ)^k * (c k j * 2^(e j)) * Bq (e j) k

theorem split_correction (n : ℕ) (c : ℕ → Fin s → ℚ) (e : Fin s → ℕ) :
    correction n c e = -∑ l ∈ Icc 1 n, (-1:ℚ)^l *
      ∑ k ∈ (range (n+1)).filter (fun k ↦ l ≤ k), piece c e l k := by
  unfold correction
  congr 1
  have h (k : ℕ) (_ : k ∈ range (n+1)) :
      ∑ j, (-1:ℚ)^k * (c k j * 2^(e j)) * Bq (e j) k =
      ∑ l ∈ Icc 1 k, (-1:ℚ)^l * piece c e l k := by
    simp_rw [piece, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show (-1:ℚ)^k * (c k j * 2^(e j)) * Bq (e j) k =
      c k j * ((-1:ℚ)^k * 2^(e j) * Bq (e j) k) by ring, Bq_expand, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [sum_congr rfl h]
  simp_rw [mul_sum]
  refine Finset.sum_comm' (fun k l ↦ ?_)
  simp only [mem_range, mem_Icc, mem_filter]
  omega

theorem grouped (c : ℕ → Fin s → ℚ) (e : Fin s → ℕ) (hp2 : p ≠ 2) (hpK : n < p)
    (ha : ∀ k ≤ n, ∀ j, vge p 0 (c k j))
    (hR : ∀ l ∈ Icc 1 n, ∑ k ∈ range (n+1), piece c e l k = 0) :
    vge p 0 (correction n c e) := by
  rw [split_correction]
  refine vge_neg (vge_sum _ _ (fun l hl ↦ ?_))
  have hl' := mem_Icc.mp hl
  suffices H : vge p 0 (∑ k ∈ (range (n+1)).filter (fun k ↦ l ≤ k), piece c e l k) by
    simpa using vge_mul (vge_neg_one_pow (p := p) l) H
  have hT : ∀ k : ℕ, k ≤ n → ¬ (p:ℤ) ∣ 2 * ((k:ℤ) - l) + 1 → vge p 0 (piece c e l k) := by
    intro k hk hd
    refine vge_sum _ _ (fun j _ ↦ ?_)
    have h1 := vge_inv_half_pow (p := p) hp2 hd (e j)
    push_cast at h1
    simpa using vge_mul (ha k hk j) h1
  -- the two singular positions cannot both occur
  have hpd : ∀ k₁ k₂ : ℕ, k₁ ≤ n → k₂ < l → l ≤ k₁ →
      (p : ℤ) ∣ 2 * ((k₁ : ℤ) - l) + 1 → (p : ℤ) ∣ 2 * ((k₂ : ℤ) - l) + 1 → False := by
    intro k₁ k₂ hk₁ hk₂ hlk h₁ h₂
    have h3 : (p : ℤ) ∣ 2 * ((k₁ : ℤ) - k₂) := by
      have := dvd_sub h₁ h₂
      have he : 2 * ((k₁ : ℤ) - l) + 1 - (2 * ((k₂ : ℤ) - l) + 1) = 2 * ((k₁ : ℤ) - k₂) := by
        ring
      rwa [he] at this
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hpz.dvd_or_dvd h3 with h4 | h4
    · have : p ∣ 2 := by exact_mod_cast h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    · have hpos : (0 : ℤ) < (k₁ : ℤ) - k₂ := by omega
      have := Int.le_of_dvd hpos h4
      omega
  set Lft := (range (n + 1)).filter (fun k => l ≤ k)
  set Rgt := (range (n + 1)).filter (fun k => ¬ l ≤ k)
  have hsplit : ∑ k ∈ Lft, piece c e l k + ∑ k ∈ Rgt, piece c e l k = 0 := by
    exact (sum_filter_add_sum_filter_not _ _ _).trans (hR l hl)
  by_cases hsing : ∃ k₁ ∈ Lft, (p : ℤ) ∣ 2 * ((k₁ : ℤ) - l) + 1
  · obtain ⟨k₁, hk₁, hd₁⟩ := hsing
    have hk₁' := mem_filter.mp hk₁
    have hRgt : vge p 0 (∑ k ∈ Rgt, piece c e l k) := by
      have hRK : ∀ k ∈ Rgt, k ≤ n := fun k hk =>
        Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
      refine vge_sum _ _ (fun k hk => hT k (hRK k hk) (fun hd => ?_))
      have hk' := mem_filter.mp hk
      exact hpd k₁ k (Nat.lt_succ_iff.mp (mem_range.mp hk₁'.1)) (by omega) hk₁'.2 hd₁ hd
    have : ∑ k ∈ Lft, piece c e l k = -∑ k ∈ Rgt, piece c e l k := by linarith
    rw [this]; exact vge_neg hRgt
  · push Not at hsing
    exact vge_sum _ _ (fun k hk => hT k
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)) (hsing k hk))

end PoweredBeta
