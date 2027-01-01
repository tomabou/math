import FastLDMI.Audit.Field.Blocks

/-! Closure of a quadrant update. There is no need to recompute a
power of two. Both widths occur in adjacent stored frames. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

set_option maxHeartbeats 400000
variable {F : Type} [Field F] [DecidableEq F] {D : ℕ → Prop} {h : ℕ}

theorem phase (e : D (width h)) (d : D (width (h+1))) {u : Solver F h}
    (b : ready D u) (p q : Bool) : ready D (stage u p q) := by
  have a : ready D (Expr.snd.left : Expr F (PivotEnv F h) (Sq F (width (h+1)))) :=
    ready.snd.left
  have g : ready D (Expr.snd.right : Expr F (PivotEnv F h) (Sq F (width (h+1)))) :=
    ready.snd.right
  have n : ready D (Expr.fst.pipe parent : Expr F (PivotEnv F h) (Frame h)) :=
    ready.fst.pipe ⟨rfl,True.intro⟩
  let j := width_pos (h+1)
  have t := (a.pair ((a.times g j d).times a j d)).pipe (ready.minus d)
  have r := t.pipe (ready.take e p q)
  have m := ((n.pair r).pipe b).pipe (ready.place e d q p)
  have l := ((ready.eye d).pair (g.times a j d)).pipe (ready.minus d)
  have v := ((ready.eye d).pair (a.times g j d)).pipe (ready.minus d)
  exact (g.pair ((l.times m j d).times v j d)).pipe (ready.plus d)

theorem step (e : D (width h)) (d : D (width (h+1))) {u : Solver F h}
    (b : ready D u) (p q : Bool) {v : Solver F (h+1)} (a : ready D v) :
    ready D (descend u p q v) :=
  (ready.fst.pair (ready.snd.pair a)).pipe (phase e d b p q)

end FastLDMI.Audit.FieldCheck
