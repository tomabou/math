import FastLDMI.Audit.LiveMM.Phase

/-! Use the stack reference in one of the four descents for the dispatch test. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur FieldCheck
open FastLDMI.Audit.Stack (Proc bind both tested Level old)

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def descend (z : F → Bool) (s : Seed) (p q : Bool) (child : Level F h)
    (prev : Level F (h+1)) (frame : Proc (PivotEnv F h) (Frame h)) :
    Level F (h+1) :=
  bind (both (call z s Expr.fst) (both (call z s Expr.snd) prev))
    (phase z s p q child frame)

theorem descend_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (p q : Bool)
    (child : Level F h) (prev : Level F (h+1)) (frame : Proc (PivotEnv F h) (Frame h)) :
    descend z s p q child prev frame = Audit.Stack.descend s p q child prev frame := by
  rw [descend,phase_eq hz]
  rfl

def four (z : F → Bool) (s : Seed) (child : Level F h) : Level F (h+1) :=
  let u := descend z s false false child (call z s Expr.zeros) (tested old)
  let v := descend z s false true child u (tested old)
  let w := descend z s true false child v (tested old)
  tested (descend z s true true child w old)

theorem four_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (child : Level F h) :
    four z s child = Audit.Stack.four s child := by
  let D := fun i => i = width (h+1)
  have d : D (width (h+1)) := rfl
  simp only [four,descend_eq hz,call_eq hz s (ready.zeros d)]
  rfl

def solve (z : F → Bool) (s : Seed) : {h : ℕ} → Env F h → Result (Sq F (width h))
  | _,(.tip,x) => tested (terminal z s) (.tip,x)
  | _,(.node a b c d,x) => four z s (fun y => solve z s y) (.node a b c d,x)
termination_by h _ => h

theorem solve_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (x : Env F h) :
    solve z s x = Audit.Stack.solve s x := by
  induction h with
  | zero =>
    rcases x with ⟨_|_,x⟩
    rw [solve,Audit.Stack.solve,terminal_eq hz]
  | succ h ih =>
    rcases x with ⟨_|⟨a,b,c,d⟩,x⟩
    rw [solve,Audit.Stack.solve,show (fun x : Env F h => solve z s x) =
      (fun x => Audit.Stack.solve s x) from funext ih,four_eq hz]

end FastLDMI.Audit.LiveMM
