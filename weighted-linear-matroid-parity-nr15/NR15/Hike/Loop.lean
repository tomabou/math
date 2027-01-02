import NR15.Run.Iterate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run

open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {x : X} {y z w : Y}
  {f : X → Y → Y} {b : X → ℕ} {test : X → Y → Bool} {n m : ℕ} {t : ℝ}

inductive Hike (test : X → Y → Bool) (f : X → Y → Y) (x : X) : Y → Y → ℕ → Prop
  | nil (y : Y) : Hike test f x y y 0
  | cons {y z : Y} {n : ℕ} (v : test x y = true) (r : Hike test f x (f x y) z n) :
      Hike test f x y z (n+1)

namespace Hike
theorem trans (p : Hike test f x y z n) (q : Hike test f x z w m) :
    Hike test f x y w (n+m) := by
  induction p with
  | nil => simpa
  | cons h _ ih => simpa [add_assoc,add_comm,add_left_comm] using cons h (ih q)

def tick (test : X → Y → Bool) (f : X → Y → Y) (b : X → ℕ) : Row (X × Y) (X × Y) :=
  fun u v t => test u.1 u.2 = true ∧ v = (u.1,f u.1 u.2) ∧ t = b u.1+1

theorem tick_bill (c : Quick F (fun u : X × Y => b u.1) (fun u => f u.1 u.2)) :
    Bill F (tick test f b) := by
  apply Bill.uniform
  intro I a v T g
  have r := ((Quick.fixed (F:=F) (fun u : X × Y => b u.1) Fixed.left).pair c)
  exact (Paid.mono (Paid.pull r a) (fun i => (g i).2.2.ge)).congr fun i => (g i).2.1.symm

theorem walk (p : Hike test f x y z n) (b : X → ℕ) :
    Walk (tick test f b) (x,y) (x,z) (n*(b x + 1 : ℝ)) n := by
  induction p with
  | nil => simpa using Walk.nil (p:=tick test f b) (x,_)
  | @cons y z n v _ ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact .cons ⟨v,rfl,rfl⟩ ih

def runs (test : X → Y → Bool) (f : X → Y → Y) (b fuel : X → ℕ) (init : X → Y) :
    Row X Y := fun x y t => ∃ k, Hike test f x (init x) y k ∧ test x y = false ∧
      k ≤ fuel x ∧ k*(b x+1 : ℝ)+1 ≤ t

theorem bill {fuel : X → ℕ} {init : X → Y}
    (c : Quick F (fun u : X × Y => b u.1) (fun u => f u.1 u.2))
    (d : Fixed F (fun u : X × Y => test u.1 u.2)) (e : Fixed F fuel)
    (g : Fixed F init) : Bill F (runs test f b fuel init) := by
  have h := (tick_bill (test:=test) c).stop d (fun v => ⟨v.1,le_trans (le_add_of_nonneg_left (by positivity)) v.2.2.ge⟩)
  apply Bill.uniform
  intro I a v T r
  choose k p q l w using r
  have u : Budget T := fun i => le_trans (le_add_of_nonneg_left (by positivity)) (w i)
  have z := ((Fixed.var.pair g).pair e).paid a u
  exact Paid.snd (z.seq (h.paid (b:=fun i => (a i,v i)) (fun i => ⟨k i,_,(p i).walk b,l i,q i,w i⟩)))
end Hike


end NR15.Run
