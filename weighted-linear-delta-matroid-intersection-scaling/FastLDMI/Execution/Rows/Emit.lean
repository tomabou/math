import FastLDMI.Execution.Rows.Gift

/-! # The packed loads and the one overwrite surrounding a subroutine -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq W]

def emit (v : Axis V) (ω : Axis W) (solver : Solver K) (p : Layout v W K)
    (D : List (W → K)) (R : Cells v W K) := do
  let _ ← ref (position p)
  let f ← ref (columns p.val.sizes p.property.2)
  let w ← ref p.val.sheet
  let x ← ref w.x
  let q ← ref x.q
  let h ← ref p.val.root
  let Z ← loadCells v q h f R
  let t ← Clay.accept (fin p.val.n) v ω (solver p.val.n) w D Z
  insert p R t

theorem advance {A B C D : Type} {f : C → D} {x : Pulse A} {y : Pulse B}
    {p : A → Pulse C} {q : B → Pulse D} (t : x.time = y.time)
    (u : Mirrors f (p x.val) (q y.val)) :
    Mirrors f (x >>= p) (y >>= q) :=
  ⟨u.1,by rw [bind_time,bind_time,t,u.2]⟩

theorem emit_ok (v : Axis V) (ω : Axis W) (solver : Solver K) (p : Layout v W K)
    (D : List (W → K)) (R : Register V W K) :
    Mirrors (Prod.map id (limit v))
      (emitAt v ω solver p.val D R) (emit v ω solver p D (limit v R)) := by
  unfold emitAt emit
  iterate 8 refine advance rfl ?_
  exact insert_ok p R _

end
end FastLDMI.Global.Slate.Rows

