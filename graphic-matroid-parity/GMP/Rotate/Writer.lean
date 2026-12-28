import GMP.Rotate.Transport

/-!
# The write operation returning to the search

An intermediate record changes only the printer. The final one
releases both active indices, records the tour edits, prepares the
new page and reactivates the two indices.
-/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart GMP.Near.Fixed
open GMP.Direct
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Near.Engine (Batch)
open GMP.Panels.FrozenChart.Printer (resultAt wordAt)

variable {n m k c d j C₁ C₂ C₃ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W V X Y : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {B : h.Bag} {u : Front (Row n m)}
  {cap : ℕ} {g : Row n m → Bool} {roll : Press.Roll W} {ids : Array ℕ}
  {p : Page F} {e : Space F}
  {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z}
  {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
  {req : Near.Tier.Request} {box : Desk} {x : Direct.Stamp.Store}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts Press.send Tracks.commit
  Dated.prepare

namespace Duo

variable (α)

def resume (w : α.Ready) := α.activate (number w.2,w)

theorem resume_checked : Checked Bit α.resume := by
  have mv := Move.comp (Move.save (F:=Bit) (X:=α.Ready) .index
    (View.comp (.snd .arg) (number_view F))) .swap
  have use := Checked.input mv α.activate_checked
  exact use

def finish (x : α.Active × Array ℕ) :=
  Cost.bind (frame α.freeze (x.2,x.1)) fun y =>
  Cost.bind (frame (successor F) (y.2.1,y.2.2,y.1)) α.resume

theorem finish_checked : Checked Bit α.finish := by
  have mv : Move Bit (fun y : Array ℕ × α.Ready => (y.2.1,y.2.2,y.1)) :=
    .comp .swap .assoc
  have post := Checked.pipe (Checked.input mv (.frame (successor_checked F))) α.resume_checked
  have use := Checked.pipe (Checked.input .swap (.frame α.freeze_checked)) post
  exact use

def advance (ask : Shelf.Get W) (x : α.Active × Dispatch.Advance) :=
  Cost.bind (frame (append F ask).run (x.1.1,x.1.2,x.2)) fun v =>
    branch (ret v.2.2.1) (fun _ => α.finish ((v.1,v.2.1),v.2.2.2))
      (fun _ => ret (v.1,v.2.1))

abbrev Reply := (α.l.Fire × α.r.Fire) × Space F × Bool × Array ℕ

theorem advance_checked (ask : Shelf.Get W) : Checked Bit (α.advance ask) := by
  have first := Checked.input (Move.assoc (X:=α.l.Fire × α.r.Fire) (Z:=Dispatch.Advance))
    (.frame (append F ask).checked)
  have yes : Move Bit (fun v : α.Reply => ((v.1,v.2.1),v.2.2.2)) :=
    .comp .unassoc (.split .arg .snd)
  have no : Move Bit (fun v : α.Reply => (v.1,v.2.1)) := .split .arg .fst
  have test : Expr Bit (fun v : α.Reply => ret v.2.2.1) := .value .bit (.fst (.snd (.snd .arg)))
  have use := Checked.pipe first (Checked.branch test
    (Checked.input yes α.finish_checked) (Checked.value no))
  exact use

def writer (ask : Shelf.Get W) : Writer α := ⟨α.advance ask,α.advance_checked ask⟩

end Duo

end GMP.Epoch
