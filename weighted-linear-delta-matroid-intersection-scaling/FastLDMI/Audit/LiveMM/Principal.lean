import FastLDMI.Audit.LiveMM.Entry
import FastLDMI.Audit.Field.Entry

/-! Full principal pivots, including the regularity test on the generalized inverse. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur FieldCheck
open FastLDMI.Audit.Stack (Proc bind both tested Level old)

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def pivotBody (z : F → Bool) (s : Seed) (hm : m ≤ width h) :
    Proc (Frame h × Sq F m × Flags m) (Bool × Sq F m) :=
  let first : Expr F (Frame h × Sq F m × Flags m) (Frame h × Sq F m × Sq F m) :=
    Expr.fst.pair (Expr.snd.pipe ((mixRows false).pair (mixRows true)))
  let second : Expr F (Frame h × Sq F m × Sq F m) (Frame h × Sq F m) :=
    Expr.fst.pair Expr.snd.left
  let G := bind (call z s second) (inverse z s m m h)
  bind (call z s first) (bind (both (call z s Expr.snd) G) (call z s (conclude hm)))

theorem pivotBody_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (hm : m ≤ width h) :
    pivotBody z s hm = (pivotEntry h hm hm).run s := by
  let D := fun i => i = m ∨ i = width h
  have l : D m := Or.inl rfl
  have d : D (width h) := Or.inr rfl
  let first : Expr F (Frame h × Sq F m × Flags m) (Frame h × Sq F m × Sq F m) :=
    Expr.fst.pair (Expr.snd.pipe ((mixRows false).pair (mixRows true)))
  have f : ready D first := ready.fst.pair <|
    ready.snd.pipe ((ready.mix l false).pair (ready.mix l true))
  dsimp only [first] at f
  simp only [pivotBody,call_eq hz s f,call_eq hz s (ready.conclude l d hm),
    inverse_eq hz,Audit.Stack.inverse_exact]
  rfl

def principal (z : F → Bool) (s : Seed) (b : Flags m) (x : Sq F m) :
    Result (Bool × Sq F m) :=
  let d := dimensions m m
  let y := pivotBody z s (fits m m).1 (d.value.stack,x,b)
  ⟨y.value,2+2+1+d.cost+1+2+2+1+y.cost⟩

theorem principal_exact (hz : ∀ a, z a = true ↔ a = 0) (s : Seed)
    (b : Flags m) (x : Sq F m) : principal z s b x = Schur.principal s b x := by
  simp only [principal,pivotBody_eq hz]
  rfl

end FastLDMI.Audit.LiveMM
