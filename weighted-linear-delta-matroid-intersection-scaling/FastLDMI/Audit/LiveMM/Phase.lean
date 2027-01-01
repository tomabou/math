import FastLDMI.Audit.LiveMM.Terminal
import FastLDMI.Audit.Eliminate

/-! One quadrant, with products in the local expressions and around the child result. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur FieldCheck
open FastLDMI.Audit.Stack (Proc bind both tested Level old)

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def times (s : Seed) (_pos : 0 < n) (f g : Proc A (Sq F n)) : Proc A (Sq F n) :=
  bind (both f g) fun x =>
    let r := multiply s n x.1 x.2
    ⟨Matrix.of r.value,1+1+r.cost⟩

theorem times_eq (s : Seed) (pos : 0 < n) (f g : Proc A (Sq F n)) :
    times s pos f g = Audit.Stack.times s pos f g := by
  simp only [times,multiply_exact]
  rfl

def phase (z : F → Bool) (s : Seed) (p q : Bool) (child : Level F h)
    (prev : Proc (PivotEnv F h) (Frame h)) : Proc (PivotEnv F h) (Sq F (width (h+1))) :=
  let X : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.left
  let G : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.right
  let side := width_pos (h+1)
  let R := (X.pair ((X.times G side).times X side)).pipe Expr.minus
  let Y := R.pipe (Expr.selectBlock (n := width h) p q)
  let H := bind (bind (both prev (call z s Y)) child) (call z s (Expr.placeBlock q p))
  let U := (Expr.eye.pair (G.times X side)).pipe Expr.minus
  let V := (Expr.eye.pair (X.times G side)).pipe Expr.minus
  let W := times s side (times s side (call z s U) H) (call z s V)
  bind (both (call z s G) W) (call z s Expr.plus)

theorem phase_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (p q : Bool)
    (child : Level F h) (prev : Proc (PivotEnv F h) (Frame h)) :
    phase z s p q child prev = Audit.Stack.phase s p q child prev := by
  let D := fun i => i = width h ∨ i = width (h+1)
  have e : D (width h) := Or.inl rfl
  have d : D (width (h+1)) := Or.inr rfl
  let X : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.left
  let G : Expr F (PivotEnv F h) (Sq F (width (h+1))) := Expr.snd.right
  have x : ready D X := ready.snd.left
  have g : ready D G := ready.snd.right
  have b := x.times g (width_pos _) d
  have a := g.times x (width_pos _) d
  have r := (x.pair (b.times x (width_pos _) d)).pipe (ready.minus d)
  have y := r.pipe (ready.take e p q)
  have u := ((ready.eye d).pair a).pipe (ready.minus d)
  have v := ((ready.eye d).pair b).pipe (ready.minus d)
  dsimp only [X,G] at g y u v
  simp only [phase,Audit.Stack.phase,times_eq,call_eq hz s y,call_eq hz s (ready.place e d q p),
    call_eq hz s u,call_eq hz s v,call_eq hz s g,call_eq hz s (ready.plus d)]

end FastLDMI.Audit.LiveMM
