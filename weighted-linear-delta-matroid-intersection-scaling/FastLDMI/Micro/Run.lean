import FastLDMI.Micro.Ast

/-!
# Interpreter and sound upper bounds

Each loop visit pays the body plus a loop test, one index operation,
a read of the current index and a write of the result or accumulator.
-/
open LDMI
namespace FastLDMI.Micro.Code
open Scan.Machine.Code
variable {V K A B C : Type} [Field K] [DecidableEq K]
  {n m : ℕ} {f : A → B}

def time {A B n} {f : A → B} (p : Code K n f) (x : A) : ℕ :=
  match p with
  | .atom a => a.time
  | @Code.scan _ _ _ _ _ _ _ _ _ _ p => p.time x
  | .pair a b => a.time x + b.time x + 2
  | .seq (f := g) a b => a.time x + b.time (g x) + 1
  | .bind (f := g) a b => a.time x + b.time (x,g x) + 3
  | .branch (p := c) t a b => t.time x + 1 + if c x then a.time x else b.time x
  | .option (p := c) t a b => t.time x + 3 + match c x with
    | none => a.time x
    | some y => b.time (x,y)
  | .cases (p := c) t a b => t.time x + 3 + Sum.elim
      (fun u => a.time (x,u)) (fun v => b.time (x,v)) (c x)
  | .tab d a => 4 + visits (fun i => a.time (x,i)) d.indices
  | @Code.mask _ _ _ _ _ _ _ d _ a => 4 + visits (fun i => a.time (x,i)) d.indices
  | .fold (f := g) (g := h) d a b =>
    a.time x + 4 + rounds (fun y i => h ((x,i),y)) (fun y i => b.time ((x,i),y)) (g x) d.indices
  | .cap a _ => a.time x

def run (p : Code K n f) (x : A) (y : B) (t : ℕ) := y = f x ∧ t = p.time x

theorem bounded (p : Code K n f) (x : A) : p.time x ≤ n := by
  induction p with
  | atom => exact le_rfl
  | scan p => exact p.bounded _
  | pair _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | seq _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | bind _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | branch _ _ _ h k l =>
    rw [time]; split <;> have := h x <;> have := k x <;> have := l x <;> omega
  | option _ _ _ h k l =>
    rw [time]
    have u := h x
    have v := k x
    split
    · omega
    · rename_i y _; have := l (x,y); omega
  | cases t a b h k l =>
    rename_i A B C D n m r p f g
    rw [time]
    have u := h x
    cases e : p x with
    | inl y => simp only [Sum.elim_inl]; have := k (x,y); omega
    | inr y => simp only [Sum.elim_inr]; have := l (x,y); omega
  | mask d _ h =>
    rw [time,Axis.len]
    exact Nat.add_le_add_left (visits_le _ (fun i => h (x,i))) _
  | tab d _ h =>
    rw [time,Axis.len]
    exact Nat.add_le_add_left (visits_le _ (fun i => h (x,i))) _
  | fold d _ _ h k =>
    rw [time,Axis.len]
    exact Nat.add_le_add (Nat.add_le_add_right (h x) _) (rounds_le _ _ _ (fun y i => k ((x,i),y)))
  | cap _ b h => rw [time]; exact (h _).trans b

def asFunction {g : A → B} (p : Code K n f) (h : ∀ x, f x = g x) : Code K n g :=
  (funext h : f = g) ▸ p

theorem unique (p : Code K n f) (x : A) :
    ∃! w : B × ℕ, p.run x w.1 w.2 ∧ w.2 ≤ n := by
  refine ⟨(f x,p.time x),⟨⟨rfl,rfl⟩,p.bounded x⟩,fun w h => ?_⟩
  exact Prod.ext h.1.1 h.1.2

end FastLDMI.Micro.Code
