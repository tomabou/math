import FastLDMI.MM.Counts

/-!
The typed multiplication expression can be run by one recursive
procedure. Its two clauses inspect the size-stack tag. The read of the
stack reference, the tag read and the branch use the three actions of
the first projection in both clauses. The height is a type index.
Only the table dimensions of the fixed bilinear formula and the
previously stored array bounds control the loops.
-/
namespace FastLDMI.Audit.Product
open MM MM.Program

variable {F : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
  {m n k a b c r h : Nat}

def tipAt (z : Task F a b c r 0) : Result (Mat F (a^0) (b^0)) :=
  let u : Program F (Task F a b c r 0) (Task F a b c r 0) := arg
  let x := u.right.right.left
  let y := u.right.right.right
  let s := u.left
  let body := tab s.cols.up
    (mul (x.up.up.cell snd.up s.tip.up.up) (y.up.up.cell s.tip.up.up snd))
  let d := (Code.rows (F := F)).run z.1
  let out := tabulate d.value (fun i => body.run (z,i))
  ⟨out.value,(1+1+1)+d.cost+1+out.cost⟩

theorem tip_exact (z : Task F a b c r 0) :
    tipAt z = (leaf a b c r).run z := rfl

def step (next : Task F a b c r h → Result (Mat F (a^h) (b^h)))
    (z : Task F a b c r (h+1)) : Result (Mat F (a^(h+1)) (b^(h+1))) :=
  let u : Program F (Task F a b c r (h+1)) (Task F a b c r (h+1)) := arg
  let w := u.right.left.right.right.run z
  let y := tabulate (Bound.given r) fun i =>
    let p := (prepare a b c r h).run (z,i)
    let t := next p.value
    (⟨t.value,p.cost+t.cost+1⟩ : Result _)
  let e := (collect a b c r h).run (z.1,w.value,y.value)
  ⟨e.value,(1+1+1)+(w.cost+(1+y.cost)+2)+2+e.cost+1⟩

theorem step_exact (child : Program F (Task F a b c r h) (Mat F (a^h) (b^h)))
    (z : Task F a b c r (h+1)) :
    step child.run z = (node child).run z := rfl

def climb : {h : Nat} → Task F a b c r h → Result (Mat F (a^h) (b^h))
  | _,(.tip,x) => tipAt (.tip,x)
  | _,(.node u v w s,x) => step (fun y => climb y) (.node u v w s,x)
termination_by h _ => h

theorem climb_exact (z : Task F a b c r h) :
    climb z = (power a b c r h).run z := by
  induction h with
  | zero =>
    rcases z with ⟨_|_,x⟩
    rw [climb,power,tip_exact]
  | succ h ih =>
    rcases z with ⟨_|⟨u,v,w,s⟩,x⟩
    rw [climb,power,show (fun z : Task F a b c r h => climb z) =
      (power a b c r h).run from funext ih,step_exact]

def run (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
  let z := (padded s.tables m n k d.value.height).run (d.value.stack,(X,Y))
  let y := climb z.value
  let out := (resize (extent m) (extent n) (arg (F := F))).run y.value
  ⟨out.value,d.cost+1+2+(z.cost+y.cost+1+out.cost+1)⟩

theorem run_exact (s : Seed) (N : Nat) (X : Mat F m k) (Y : Mat F k n) :
    run s N X Y = s.run N X Y := by
  simp only [run,climb_exact]
  rfl

end FastLDMI.Audit.Product
