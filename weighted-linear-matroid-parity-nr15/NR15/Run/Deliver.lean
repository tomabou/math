import NR15.Run.Plan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Pipe
variable {S : Type}


variable {q : Open S} {g : Advance S X} {d l r u : Mem S} {v w : S} {y : X}
    {xs ys zs : List X} {A K : ℝ}

abbrev Driver (S X : Type) := Deck S X × ℕ
def more (f : X → Bool) (a : Driver S X) := f a.1.2
def step (q : Open S) (g : Advance S X) (f : X → Bool) :
    Row (Driver S X) (Driver S X) := fun a b t =>
  more f a = true ∧ request q g a b.1 t ∧ b.2 = a.2

theorem step_code (c : Bill F (request q g)) (f : X → Bool) : Bill F (step q g f) := by
  apply Bill.uniform
  intro I a b T m
  have p := (c.paid (a:=a) (b:=fun i => (b i).1) (T:=T) fun i => (m i).2.1)
  exact (p.pair Paid.input.snd).congr fun i => Prod.ext rfl (m i).2.2.symm

inductive Closed (f : X → Bool) : X → List X → X → Prop
  | stop {x : X} : f x = false → Closed f x [] x
  | next {x y z : X} {xs : List X} :
      f x = true → Closed f y xs z → Closed f x (y::xs) z

variable {f : X → Bool}

theorem Closed.last (h : Closed f x xs y) : f y = false := by
  induction h with
  | stop a => exact a
  | next _ _ ih => exact ih

theorem Supply.drive (p : Supply q g n d xs t) (h : Closed f x xs y) :
    ∃ r, Walk (step q g f) ((d,x),n) ((r,y),n) t xs.length := by
  induction p generalizing x with
  | nil =>
    cases h
    exact ⟨_,.nil _⟩
  | @cons d j u us t b m _ ih =>
    cases h with
    | next l e =>
      obtain ⟨r,w⟩ := ih e
      exact ⟨r,Walk.cons (p:=step q g f) (x:=((d,x),n)) (y:=((j,u),n)) ⟨l,m x,rfl⟩ w⟩

def Delivers (q : Open S) (g : Advance S X) (f : X → Bool) :
    Row (Driver S X × ℕ) X := fun a y t =>
  ∃ xs K A, 0 ≤ K ∧ Plan q g K A a.1.1.1 a.1.2 xs ∧ Closed f a.1.1.2 xs y ∧
    xs.length ≤ a.2 ∧ xs.length * (a.1.2*K+A) + a.1.2*A + 1 ≤ t

theorem paid (c : Bill F (request q g)) (o : Fixed F f) : Bill F (Delivers q g f) := by
  have t := (step_code c f).stop (test:=more f) (Fixed.var.fst.snd.seq o)
    (fun {_ _ _} l => ⟨l.1,Dive.one l.2.1⟩)
  apply Bill.uniform
  intro I a b T m
  have v (i : I) : ∃ r, Stopped (step q g f) (more f) (a i)
      ((r,b i),(a i).1.2) (T i) := by
    obtain ⟨xs,K,A,h,p,u,k,l⟩ := m i
    obtain ⟨_,w,y⟩ := p.fee h
    obtain ⟨r,z⟩ := w.drive u
    exact ⟨r,_,_,z,k,u.last,(add_le_add_left y _).trans l⟩
  choose r z using v
  exact (t.paid z).fst.snd

end Pipe

end NR15.Run
