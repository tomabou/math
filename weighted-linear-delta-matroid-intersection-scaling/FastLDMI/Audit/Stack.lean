import FastLDMI.MM.Recursive
import FastLDMI.Audit.Product

/-!
One procedure for all heights of the elimination stack. This file
defines the composition rules and the base case. The stack tag selects
the recursion clause. The read, tag access and branch in this test
are the same three operations already present in a frame projection.
No height-dependent program needs to be generated or looked up.
-/
namespace FastLDMI.Audit.Stack
open MM MM.Schur

variable {F A B C : Type} [Field F] [DecidableEq F] {h n : ℕ}

abbrev Proc (A B : Type) := A → Result B

def both (f : Proc A B) (g : Proc A C) : Proc A (B × C) := fun x =>
  let l := f x
  let r := g x
  ⟨(l.value,r.value),l.cost+r.cost+2⟩

def bind (f : Proc A B) (g : Proc B C) : Proc A C := fun x =>
  let l := f x
  let r := g l.value
  ⟨r.value,l.cost+r.cost+1⟩

def tested (f : Proc A B) : Proc A B := fun x =>
  let t := f x
  ⟨t.value,(1+1+1)+t.cost⟩

theorem both_left (f : Proc A B) (g : Proc A C) :
    both (tested f) g = tested (both f g) := by
  funext x; simp [both,tested,Nat.add_assoc]

theorem both_right (f : Proc A B) (g : Proc A C) :
    both f (tested g) = tested (both f g) := by
  funext x; simp [both,tested,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem bind_left (f : Proc A B) (g : Proc B C) :
    bind (tested f) g = tested (bind f g) := by
  funext x; simp [bind,tested,Nat.add_assoc]

theorem bind_right (f : Proc A B) (g : Proc B C) :
    bind f (tested g) = tested (bind f g) := by
  funext x; simp [bind,tested,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Tabulate the unique row and the unique cell. -/
def one (p : Proc ((A × Fin 1) × Fin 1) F) : Proc A (Sq F 1) := fun x =>
  let y := tabulate (Bound.given 1) fun i =>
    let z := tabulate (Bound.given 1) fun j => p ((x,i),j)
    (⟨z.value,1+z.cost⟩ : Result _)
  ⟨Matrix.of y.value,1+y.cost⟩

omit [Field F] [DecidableEq F] in
theorem one_test (p : Proc ((A × Fin 1) × Fin 1) F) :
    one (tested p) = tested (one p) := by
  funext x
  simp only [one,tested,tabulate,vec_get,List.finRange_succ,List.finRange_zero,
    List.map_nil,visits]
  congr 1
  omega

abbrev TipInput (F : Type) := (Env F 0 × Fin 1) × Fin 1

def tipBody (s : Seed) (pos : Proc (Env F 0) (Fin 1)) : Proc (Env F 0) (Sq F 1) :=
  let p : Expr F (Env F 0) (Fin 1) := Expr.fst.pipe tip
  let key : Proc (TipInput F) (Fin 1) := bind (Expr.fst.run (F := F) s)
    (bind (Expr.fst.run (F := F) s) pos)
  let mat : Expr F (TipInput F) (Sq F 1) := Expr.snd.up.up
  let row : Proc (TipInput F) (Fin 1 → F) :=
    bind (both (mat.run s) key) ((Op.basic (F := F) Code.read).run s)
  let cell := bind (both row (p.up.up.run s)) ((Op.basic (F := F) Code.read).run s)
  one (bind cell (Op.invert.run s))

theorem tipBody_exact (s : Seed) :
    tipBody s ((Expr.fst (F := F)).pipe tip |>.run s) = (leaf (F := F)).run s := rfl

theorem tipBody_test (s : Seed) (pos : Proc (Env F 0) (Fin 1)) :
    tipBody s (tested pos) = tested (tipBody s pos) := by
  simp only [tipBody,bind_right,both_right,bind_left,both_left,one_test]

/-- The zero index of the already recognized tip and a local binding. -/
def tipIndex : Proc (Env F 0) (Fin 1) := fun x => ⟨x.1.tipIndex,1+1⟩

theorem tip_exact (s : Seed) :
    tested (tipBody s tipIndex) = (leaf (F := F)).run s := by
  rw [← tipBody_test]
  exact tipBody_exact (F:=F) s

end FastLDMI.Audit.Stack
