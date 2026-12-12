module

public import PeriodicDirichlet.Average

@[expose] public section
noncomputable section
namespace PeriodicDirichlet
open AsymptoticBeta Finset
variable {P V : Primes} {X : ℝ} {n : ℕ}

def width (P V : Primes) := period (P ∪ V)

theorem width_pos (P V : Primes) : 0 < width P V := period_pos _

def lengthAt (P V : Primes) (X : ℝ) (i : ℕ) := ⌊X * boost P i / width P V⌋₊

def blocks (P V : Primes) (X : ℝ) :=
  (Icc 1 (width P V)).sigma fun i ↦ range (lengthAt P V X i)

def number (P V : Primes) (x : Address) := x.1 + x.2 * width P V

def indices (P V : Primes) (X : ℝ) := (blocks P V X).image (number P V)

theorem mem_blocks {x : Address} :
    x ∈ blocks P V X ↔ (1 ≤ x.1 ∧ x.1 ≤ width P V) ∧ x.2 < lengthAt P V X x.1 := by
  simp [blocks]

theorem number_inj (P V : Primes) (X : ℝ) : Set.InjOn (number P V) (blocks P V X) := by
  rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
  simp only [mem_coe,mem_blocks] at hi hj
  simp only [number] at he
  rcases lt_trichotomy k l with h|rfl|h
  · have ht := Nat.mul_le_mul_right (width P V) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at ht
    omega
  · have : i = j := by omega
    rw [this]
  · have ht := Nat.mul_le_mul_right (width P V) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at ht
    omega

theorem length_le (hX : 0 ≤ X) (i : ℕ) :
    (lengthAt P V X i:ℝ) * width P V ≤ X * boost P i := by
  have hp := width_pos P V
  have hb := boost_pos P i
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem index_upper (hX : 0 ≤ X) (hn : n ∈ indices P V X) :
    0 < n ∧ (n:ℝ) ≤ X * boost P n := by
  obtain ⟨⟨i,k⟩,h,rfl⟩ := mem_image.mp hn
  simp only [mem_blocks] at h
  refine ⟨Nat.add_pos_left h.1.1 _,?_⟩
  have hi : (i:ℝ) ≤ width P V := by exact_mod_cast h.1.2
  have hk : (k:ℝ)+1 ≤ lengthAt P V X i := by exact_mod_cast h.2
  have hh : boost P (i+k*width P V) = boost P i := boost_periodic subset_union_left i k
  simp only [number,hh,Nat.cast_add,Nat.cast_mul]
  linarith [length_le (P := P) (V := V) hX i,
    mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (width P V))]

theorem index_inner (hn : 0 < n) (h : (n:ℝ) ≤ (X-width P V)*boost P n) :
    n ∈ indices P V X := by
  let j := (n-1)%width P V + 1
  let k := (n-1)/width P V
  have hm := width_pos P V
  have hj : 1 ≤ j ∧ j ≤ width P V := by
    have := Nat.mod_lt (n-1) hm
    unfold j;omega
  have he : j + k*width P V = n := by
    have := Nat.mod_add_div (n-1) (width P V)
    unfold j k;rw [mul_comm _ (width P V)];omega
  refine mem_image.mpr ⟨⟨j,k⟩,mem_blocks.mpr ⟨hj,?_⟩,he⟩
  change k+1 ≤ ⌊X * boost P j / width P V⌋₊
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  have hh : boost P (j+k*width P V) = boost P j := boost_periodic subset_union_left j k
  rw [← he,hh] at h
  push_cast at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) j,
    le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (width P V)) (boost_one P j)]

end PeriodicDirichlet
