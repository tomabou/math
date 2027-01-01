import FastLDMI.Audit.Stack

/-!
Elimination by four recursive block calls. The operational clauses
use the physical stack from Dimensions.build. Each projection of a
child stack charges the projection and branch, including the test used
to choose the main recursion clause.
-/
namespace FastLDMI.Audit.Stack
open MM MM.Schur

variable {F A B C : Type} [Field F] [DecidableEq F] {h n : ℕ}

abbrev Level (F : Type) (h : ℕ) := Proc (Env F h) (Sq F (width h))

def times (s : Seed) (pos : 0 < n) (f g : Proc A (Sq F n)) : Proc A (Sq F n) :=
  bind (both f g) ((Op.product pos le_rfl le_rfl le_rfl).run s)

theorem both_run (s : Seed) (e : Expr F A B) (f : Expr F A C) :
    both (e.run s) (f.run s) = (e.pair f).run s := rfl

theorem bind_run (s : Seed) (e : Expr F A B) (f : Expr F B C) :
    bind (e.run s) (f.run s) = (e.pipe f).run s := rfl

theorem times_run (s : Seed) (pos : 0 < n) (e f : Expr F A (Sq F n)) :
    times s pos (e.run s) (f.run s) = (e.times f pos).run s := rfl

def phase (s : Seed) (p q : Bool) (child : Level F h)
    (prev : Proc (PivotEnv F h) (Frame h)) : Proc (PivotEnv F h) (Sq F (width (h+1))) :=
  let X : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.left
  let G : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.right
  let side := width_pos (h+1)
  let R := (X.pair ((X.times G side).times X side)).pipe Expr.minus
  let Y := R.pipe (Expr.selectBlock (n := width h) p q)
  let H := bind (bind (both prev (Y.run s)) child) ((Expr.placeBlock q p).run s)
  let U := (Expr.eye.pair (G.times X side)).pipe Expr.minus
  let V := (Expr.eye.pair (X.times G side)).pipe Expr.minus
  let W := times s side (times s side (U.run s) H) (V.run s)
  bind (both (G.run s) W) (Expr.plus.run s)

def up (s : Seed) : Proc (PivotEnv F h) (Frame h) := ((Expr.fst (F := F)).pipe parent).run s

theorem phase_exact (s : Seed) (p q : Bool) (child : Solver F h) :
    phase s p q (child.run s) (up s) = (stage child p q).run s := by
  simp only [phase,up,both_run,bind_run,times_run]
  rfl

theorem phase_test (s : Seed) (p q : Bool) (child : Level F h)
    (prev : Proc (PivotEnv F h) (Frame h)) :
    phase s p q child (tested prev) = tested (phase s p q child prev) := by
  simp only [phase,times,both_left,both_right,bind_left]

def descend (s : Seed) (p q : Bool) (child : Level F h)
    (prev : Level F (h+1)) (frame : Proc (PivotEnv F h) (Frame h)) :
    Level F (h+1) :=
  bind (both (Expr.fst.run (F := F) s) (both (Expr.snd.run (F := F) s) prev))
    (phase s p q child frame)

theorem descend_exact (s : Seed) (p q : Bool) (child : Solver F h) (prev : Solver F (h+1)) :
    descend s p q (child.run s) (prev.run s) (up s) =
      (Schur.descend child p q prev).run s := by
  simp only [descend,phase_exact,both_run,bind_run]
  rfl

/-- Dereference the parent of an already tested node and bind it. -/
def old : Proc (PivotEnv F h) (Frame h) := fun x => ⟨x.1.parent,1+1⟩

theorem descend_test (s : Seed) (p q : Bool) (child : Level F h) (prev : Level F (h+1)) :
    tested (descend s p q child prev old) = descend s p q child prev (up s) := by
  rw [show up (F:=F) (h:=h) s = tested old from rfl]
  simp only [descend,phase_test,bind_right]

def four (s : Seed) (child : Level F h) : Level F (h+1) :=
  let u := descend s false false child (Expr.zeros.run s) (up s)
  let v := descend s false true child u (up s)
  let w := descend s true false child v (up s)
  tested (descend s true true child w old)

theorem four_exact (s : Seed) (h : ℕ) :
    four (F := F) s ((recursive h).run s) = (recursive (h+1)).run s := by
  simp only [four,descend_test,descend_exact]
  rfl

def solve (s : Seed) : {h : ℕ} → Env F h → Result (Sq F (width h))
  | _,(.tip,x) => tested (tipBody s tipIndex) (.tip,x)
  | _,(.node a b c d,x) => four s (fun y => solve s y) (.node a b c d,x)
termination_by h _ => h

theorem solve_exact (s : Seed) (x : Env F h) :
    solve s x = (recursive h).run s x := by
  induction h with
  | zero =>
    rcases x with ⟨_|_,x⟩
    rw [solve,tip_exact,recursive]
  | succ h ih =>
    rcases x with ⟨_|⟨a,b,c,d⟩,x⟩
    rw [solve,show (fun x : Env F h => solve s x) = (recursive h).run s from funext ih,
      four_exact]

end FastLDMI.Audit.Stack
