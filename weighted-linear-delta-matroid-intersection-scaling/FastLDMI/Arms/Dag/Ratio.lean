import FastLDMI.Arms.Dag.Solve

/-! # Columns with proportional external entries -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w : Finset I} {i j : I}

def Ratio (s : Finset I) (p x : Col I K) :=
  ∃ c : K, x.f = c * p.f ∧ x.e = c * p.e ∧ ∀ i ∈ s, x.r i = c * p.r i

section
omit [LinearOrder I]

theorem Ratio.eval (a : Ratio s p x) :
    ∃ c : K, ∀ u : Col I K, u.on s → u.eval x = c * u.eval p := by
  obtain ⟨c,b,d,e⟩ := a
  refine ⟨c,fun u k => ?_⟩
  rw [Col.eval,Col.eval,b,d,support_dot k (w := c • p.r) e,dotProduct_smul,smul_eq_mul]
  ring

theorem Ratio.transfer (a : Ratio s p x) (k : u.on s) (l : v.on s)
    (e : u.eval p = v.eval p) : u.eval x = v.eval x := by
  obtain ⟨c,q⟩ := a.eval
  rw [q _ k,q _ l,e]

theorem Ratio.kill (a : Ratio s p x) (k : u.on s)
    (e : u.eval p = 0) : u.eval x = 0 :=
  (a.transfer k (zero_on _) (e.trans (zero_eval _).symm)).trans (zero_eval _)

omit [Fintype I] in
theorem Ratio.refl (s : Finset I) (p : Col I K) : Ratio s p p :=
  ⟨1,by simp⟩

omit [Fintype I] in
theorem Ratio.sub (a : Ratio s p x) (n : t ⊆ s) : Ratio t p x := by
  obtain ⟨c,b,d,e⟩ := a
  exact ⟨c,b,d,fun _ m => e _ (n m)⟩

omit [Fintype I] in
theorem Ratio.follow (a : Ratio s p x) (b : Ratio s x y) : Ratio s p y := by
  obtain ⟨c,k,d,e⟩ := a
  obtain ⟨q,l,g,r⟩ := b
  exact ⟨q*c,by rw [l,k,mul_assoc],by rw [g,d,mul_assoc],
    fun i n => by rw [r i n,e i n,mul_assoc]⟩

def Interior (M : I → Col I K) (s w : Finset I) (p x : Col I K) :=
  ∀ u v : Col I K, u.on s → v.on w → v.f = 0 → v.e = 0 →
    (∀ i ∈ w, u.eval (M i) + v.eval (M i) = 0) →
    u.eval x + v.eval x = 0 → u.eval p = 0 ∧ v = 0

def Col.sum (u v : Col I K) : Col I K := ⟨u.f+v.f,u.e+v.e,u.r+v.r⟩

theorem Col.sum_eval (u v z : Col I K) : (u.sum v).eval z = u.eval z + v.eval z := by
  simp only [Col.eval,Col.sum,add_dotProduct];ring

end

omit [Fintype I] in
theorem Col.sum_on (a : u.on s) (b : v.on w) : (u.sum v).on (s ∪ w) := by
  intro i n
  simp only [mem_union,not_or] at n
  simp [Col.sum,a _ n.1,b _ n.2]

omit [Fintype I] in
theorem Col.split (a : u.on (s ∪ w)) (b : Disjoint s w) :
    ∃ v z : Col I K, v.on s ∧ z.on w ∧ z.f = 0 ∧ z.e = 0 ∧ u = v.sum z := by
  obtain ⟨r,t,k,l,e⟩ := parts_sum b a
  exact ⟨⟨u.f,u.e,r⟩,⟨0,0,t⟩,k,l,rfl,rfl,by simp [Col.sum,← e]⟩

end FastLDMI.Arms.Dag
