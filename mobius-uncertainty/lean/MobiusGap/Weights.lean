module
public import MobiusGap.Series
@[expose] public section

/-! Comparison of weighted sums on rows and on the original support. -/
noncomputable section
open Finset
namespace MobiusGap

def onSet (K : ℕ → Prop) [DecidablePred K] (g : ℕ → ℂ) (n : ℕ) :=
  if K n then g n else 0

def A (g : ℕ → ℂ) (s : ℝ) (P : Finset ℕ) := mass (wt s) P (fun S => g (num S))

def B (s : ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1 + wt s p)

variable {s : ℝ} {m n : ℕ} {P Q : Finset ℕ} {u v f g : ℕ → ℂ}

theorem A_nn (g : ℕ → ℂ) (s : ℝ) (P : Finset ℕ) : 0 ≤ A g s P :=
  mass_nn (wt_nn s) _ _

theorem B_nn (s : ℝ) (P : Finset ℕ) : 0 ≤ B s P :=
  prod_nonneg fun p _ => add_nonneg zero_le_one (wt_nn s p)

theorem A_sum (g : ℕ → ℂ) (s : ℝ) (P : Finset ℕ) :
    A g s P = ∑ S ∈ P.powerset, term g s (num S) := by
  simp only [A,mass,term,wt_num]

theorem A_bound (g : ℕ → ℂ) (hs : 1 < s) (hp : Good 1 P) :
    A g s P ≤ D (onSet Squarefree g) s := by
  rw [A_sum]
  apply coded hs _ _ Nat.primeFactors
  intro S hS h
  have hg := hp.subset (mem_powerset.mp hS)
  have ne : g (num S) ≠ 0 := fun he => h (by simp [term,he])
  exact ⟨_,hg.factors,by simpa [onSet,hg.sf] using ne,by simp [term,ne]⟩

theorem Row.bound (h : Row m u v) (hu : u 1 ≠ 0) (hp : Good m P) (s : ℝ) :
    B s P ≤ A u s P * A v s P :=
  cube_bound (wt_nn s) (h.pair hp) (by simpa [num] using hu)

theorem LiftSupport.bound {K : ℕ → Prop} [DecidablePred K]
    (h : LiftSupport m u g K) (hp : Good m P) (hs : 1 < s) :
    wt s m * A u s P ≤ D (onSet K g) s := by
  rw [A_sum,mul_sum]
  apply coded hs _ _ (fun z => (shrink m z).primeFactors)
  intro S hS hz
  have hg := hp.subset (mem_powerset.mp hS)
  have ne : u (num S) ≠ 0 := fun he => hz (by simp [term,he])
  obtain ⟨d,hd,hu,hk⟩ := h _ hg.sf.ne_zero.bot_lt hg.cop ne
  refine ⟨d*num S,?_,by simpa [onSet,hk] using hu,?_⟩
  · have hgcd := Nat.gcd_mul_of_coprime_of_dvd hg.cop (Nat.mem_divisors.mp hd).1
    rw [shrink,mul_comm d,hgcd,Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hd),hg.factors]
  · rw [term,ite_eq_right ne,← wt_mul]
    exact wt_anti hs (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hg.sf.ne_zero.bot_lt)
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mem_divisors.mp hd).2.bot_lt
        (Nat.mem_divisors.mp hd).1))

theorem D_split (g : ℕ → ℂ) (hs : 1 < s) :
    D g s = D (onSet Squarefree g) s + D (onSet (fun n => ¬Squarefree n) g) s := by
  unfold D
  rw [← (term_sum _ hs).tsum_add (term_sum _ hs)]
  apply tsum_congr
  intro n
  by_cases h : Squarefree n <;> simp [onSet,term,h]

theorem A_le (g : ℕ → ℂ) (hs : 1 < s) (hp : Good 1 P) : A g s P ≤ D g s :=
  (A_bound g hs hp).trans <| (le_add_of_nonneg_right (D_nn _ _)).trans_eq (D_split g hs).symm

theorem LiftSupport.all (h : LiftSupport m u g (fun _ => True))
    (hp : Good m P) (hs : 1 < s) : wt s m * A u s P ≤ D g s := by
  have eq : onSet (fun _ => True) g = g := by funext n; simp [onSet]
  simpa only [eq] using h.bound hp hs

theorem LiftSupport.disjoint (h : LiftSupport m u g (fun n => ¬ Squarefree n))
    (hp : Good m Q) (hq : Good 1 P) (hs : 1 < s) :
    A g s P + wt s m * A u s Q ≤ D g s := by
  rw [D_split g hs]
  exact add_le_add (A_bound _ hs hq) (h.bound hp hs)

theorem Pair.bound (h : Pair f g) (hg : g 1 ≠ 0) (hp : Good 1 P) (s : ℝ) :
    B s P ≤ A g s P * A f s P :=
  Row.bound (m := 1) (fun _ hr _ => h _ hr) hg hp s

theorem Pair.two_cubes (h : Pair f g) (hg : g 1 ≠ 0) (hn : 1 < n) (hf : f n ≠ 0)
    (hp : Good 1 P) (hq : Good (n^2) Q) (hs : 1 < s) :
    B s P + wt s (n^2)^2 * B s Q ≤ D g s * D f s := by
  obtain ⟨u,v,hr,hu,hd⟩ := h.extra hn hf
  refine (add_le_add (h.bound hg hp s)
    (mul_le_mul_of_nonneg_left (hr.bound hu hq s) (sq_nonneg (wt s (n^2))))).trans ?_
  have hu' := mul_nonneg (wt_nn s (n^2)) (A_nn u s Q)
  have hv' := mul_nonneg (wt_nn s (n^2)) (A_nn v s Q)
  rcases hd with ⟨h1,h2⟩|⟨h1,h2⟩
  · have l := mul_le_mul (A_le g hs hp) le_rfl (A_nn f s P) (D_nn g s)
    have t := mul_le_mul_of_nonneg_right (h1.all hq hs) hv'
    have r := mul_le_mul_of_nonneg_left (h2.disjoint hq hp hs) (D_nn g s)
    linarith only [l,t,r]
  · have l := mul_le_mul_of_nonneg_left (A_le f hs hp) (A_nn g s P)
    have t := mul_le_mul_of_nonneg_left (h2.all hq hs) hu'
    have r := mul_le_mul_of_nonneg_right (h1.disjoint hq hp hs) (D_nn f s)
    linarith only [l,t,r]

end MobiusGap
