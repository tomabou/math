import NR53.DelayRecipe

/-! Proof rules for a uniform read recipe, covering the setup of its result and every component suspended by a nested array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

def Makes (F : Type) [Field F] [DecidableEq F] (r : I → Mem R)
    (a : I → X) (b : I → Y) (n : I → ℕ) : Prop :=
  ∃ (p : ReadRecipe F R X Y) (C : ℕ), ∀ i,
    (p.run (r i) (a i)).1 = b i ∧ p.Fits (r i) (C * n i) (a i)

variable {a : I → X} {b : I → Y} {c : I → Z} {r : I → Mem R} {n m : I → ℕ}

theorem Paid.nat {n : I → ℕ} (h : Paid F a b (fun i => (n i:ℝ))) :
    ∃ (p : Code F X Y) (C : ℕ), ∀ i, (p.run (a i)).1 = b i ∧ (p.run (a i)).2 ≤ C*n i := by
  obtain ⟨p,C,t⟩ := h
  exact ⟨p,C,fun i => ⟨(t i).1,by apply (Nat.cast_le (α:=ℝ)).mp;rw [Nat.cast_mul];exact (t i).2⟩⟩

theorem Paid.makes (h : Paid F a b (fun i => (n i:ℝ))) (r : I → Mem R) : Makes F r a b n := by
  obtain ⟨p,C,t⟩ := h.nat
  exact ⟨.plain p,C,fun i => ⟨(t i).1,(t i).2,trivial⟩⟩

namespace Makes

theorem fixed {f : X → Y} (g : Fixed F f) (a : I → X) (r : I → Mem R)
    (l : ∀ i, 1 ≤ n i) : Makes F r a (fun i => f (a i)) n :=
  (g.paid a (T:=fun i => (n i:ℝ)) (fun i => by change (1:ℝ) ≤ n i;exact_mod_cast l i)).makes r

theorem congr (g : Makes F r a b n) {b' : I → Y} (h : ∀ i, b i = b' i) :
    Makes F r a b' n := funext h ▸ g

theorem pull (g : Makes F r a b n) (j : J → I) :
    Makes F (fun i => r (j i)) (fun i => a (j i)) (fun i => b (j i)) (fun i => n (j i)) := by
  obtain ⟨p,C,t⟩ := g
  exact ⟨p,C,fun i => t (j i)⟩

theorem pair (g : Makes F r a b n) (h : Makes F r a c n) :
    Makes F r a (fun i => (b i,c i)) n := by
  obtain ⟨p,C,u⟩ := g
  obtain ⟨q,D,t⟩ := h
  refine ⟨.pair p q,C+D,fun i => ?_⟩
  rw [Nat.add_mul]
  obtain ⟨v,e,k⟩ := u i
  obtain ⟨w,l,f⟩ := t i
  exact ⟨congrArg₂ Prod.mk v w,Nat.add_le_add e l,k.mono (Nat.le_add_right _ _),
    f.mono (Nat.le_add_left _ _)⟩

theorem ref {j : I → ℕ} (g : Paid F a j (fun i => (n i:ℝ))) (r : I → Mem R)
    (l : ∀ i, 1 ≤ n i) : Makes F r a (fun i => r i (j i)) n := by
  obtain ⟨p,C,t⟩ := g.nat
  refine ⟨.ref p,C+1,fun i => ⟨congrArg (r i) (t i).1,?_,trivial⟩⟩
  rw [Nat.succ_mul]
  exact Nat.add_le_add (t i).2 (l i)

theorem array {f : I → Mem Y} (l : ∀ i, 1 ≤ n i)
    (g : Makes F (fun j : I × ℕ => r j.1) (fun j => (a j.1,j.2))
      (fun j => f j.1 j.2) (fun j => n j.1)) : Makes F r a f n := by
  obtain ⟨p,C,t⟩ := g
  refine ⟨.array p,C+1,fun i => ?_⟩
  rw [Nat.succ_mul]
  exact ⟨funext (fun j => (t (i,j)).1),(l i).trans (Nat.le_add_left _ _),
    fun j => (t (i,j)).2.mono (Nat.le_add_right _ _)⟩

end Makes

theorem Paid.feed (p : Paid F a b (fun i => (n i:ℝ))) (h : Makes F r b c n) :
    Makes F r a c n := by
  obtain ⟨p,C,u⟩ := p.nat
  obtain ⟨q,D,t⟩ := h
  refine ⟨.prepare p q,C+D,fun i => ?_⟩
  simp only [ReadRecipe.Fits,ReadRecipe.run,ReadRecipe.Safe,(u i).1,Nat.add_mul]
  exact ⟨(t i).1,Nat.add_le_add (u i).2 (t i).2.1,(t i).2.2.mono (Nat.le_add_left _ _)⟩

end NR53
