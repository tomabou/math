import WLMI.PivotBits.ObserveLoop

/-! # Arbitrary support answers in the two-store search -/
noncomputable section
namespace WLMI.PivotBits.Near
open WLMI.Model WLMI.Delay WLMI.Sparse
variable {K : Type} [Field K] [DecidableEq K] {r n h l : ℕ}
    (J : Sparse.Kit K r n h l) (M : MM.Shapes) (L T : ℕ)

def side (i : Bool) (v : Sparse.Packs K r n) := if i then v.1 else v.2

def port (i : Bool) (s : Sparse.State J) := side i s.1.1

theorem paired_read (i : Bool) (x : RewindIn J) :
    let p := (undoCode J L T M).run x
    Advance (port J i x.2.2) (port J i p.1) p.2 := by
  have h := paired J M x L T
  cases i
  · exact h.2
  · exact h.1

/-- Keep the stack handler abstract when checking the four-way branch. -/
private def select (p : Cmd K (RewindIn J) (Sparse.State J)) :
    Cmd K (Arguments J) (Return J) :=
  .sum (.atom .snd) (gotoCode J).program
    (.sum (.atom .snd) (missCode J).program
      (.sum (.atom .snd) (skipCode J).program
        (.seq (.pair (.seq (extract J).program p) (saved J).program) (.atom .left))))

private theorem select_safe (i : Bool) (p : Cmd K (RewindIn J) (Sparse.State J))
    (hp : ∀ y, Advance (port J i y.2.2) (port J i (p.run y).1) (p.run y).2)
    (x : Arguments J) :
    let q := (select J p).run x
    Advance (port J i x.1.2.1) (view (fun s : Job J => port J i s.1) (port J i) q.1) q.2 := by
  rcases x with ⟨x,g | (u | (y | s))⟩
  · cases g <;> simp only [select,Cmd.run,addCost,((gotoCode J).spec _).1] <;>
      exact Advance.refl _ _
  · simp only [select,Cmd.run,addCost,((missCode J).spec _).1]
    exact Advance.refl _ _
  · simp only [select,Cmd.run,addCost,((skipCode J).spec _).1]
    exact Advance.refl _ _
  · simp only [select,Cmd.run,addCost,((extract J).spec _).1]
    exact (hp (x.1,s,x.2.1)).mono (by omega)

theorem sparse_dispatch (i : Bool) (x : Arguments J) :
    let p := (dispatch J L T M).run x
    Advance (port J i x.1.2.1) (view (fun s : Job J => port J i s.1) (port J i) p.1) p.2 :=
  select_safe J i (undoCode J L T M) (paired_read J M L T i) x

theorem sparse_step (i : Bool) (x : StepIn J) :
    let p := (stepCode J L T M).run x
    Advance (port J i x.2.1) (view (fun s : Job J => port J i s.1) (port J i) p.1) p.2 :=
  preprocess (askCode J L) (dispatch J L T M) (fun u => port J i u.2.1)
    (view (fun s : Job J => port J i s.1) (port J i)) x
    (sparse_dispatch J M L T i _)

theorem sparse_phase (i : Bool) (x : InitIn K r n l) :
    let p := (phase J T M).run x
    Advance (side i x.2.1) (side i p.1.1) p.2 :=
  indexed (Layer.limit r n) (initCode J (Layer.floor r n) T) (stepCode J (Layer.floor r n) T M)
    (.atom .snd) (unpackCode J) (fun s : Job J => port J i s.1) (port J i)
    (fun u : Thin K r n => side i u.1) (fun u : Thin K r n => side i u.1)
    (fun _ => rfl) (sparse_step J M (Layer.floor r n) T i) (fun _ => rfl) (fun _ => rfl) x

end WLMI.PivotBits.Near
