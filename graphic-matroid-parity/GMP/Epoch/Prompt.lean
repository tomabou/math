import GMP.Epoch.Issue
import GMP.Epoch.Look

/-! # Producing a checked numerical prompt in the shared workspace -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Direct GMP.Near.Fixed 
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}
variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}
open GMP.Near.Engine (Prompt Batch)
open GMP.Near.Pure (Values)
open GMP.Panels.Dispatch (Request)
variable {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {H : Near.Short.Menu × Near.Short.Menu} {vals : Values} {q₁ : Near.Tier.Request}

def attach (f : Focus V X) (Y : Type) : Focus (V × Y) (X × Y) where
  R := f.R
  split z := ((f.split z.1).1,(f.split z.1).2,z.2)
  join z := (f.join (z.1,z.2.1),z.2.2)
  split_ok := .comp (.split f.split_ok .arg) .assoc
  join_ok := .comp .unassoc (.split f.join_ok .arg)
  restore z := by simp only [Prod.mk.eta,f.restore]

def preparePrompt (f : Bool) (e : Space F) :=
  Near.Tier.probe f ((target F).split e |>.2,request e)

theorem prompt_ok (F : Thick.Device W Data) (f : Bool) :
    Checked Bit (fun e : Space F => keep e (preparePrompt f e)) := by
  let l := attach (target F) Near.Tier.Request
  have see := checkedFocus l.split_ok l.join_ok l.restore (Near.Tier.checked f)
  have pre : Move Bit (fun e : Space F => (e,request e)) :=
    .save (by certify_cost) (inputs F).issue_ok
  have res := Checked.input pre (Checked.output see (.split .fst .arg))
  exact res

def putIssue (z : α.Active) (q : Near.Tier.Request) : α.Active :=
  (z.1,publish z.2 q)

def respond (α : Duo (Space F)) (f : Bool) (z : α.Active) :=
  Cost.bind (keep z (preparePrompt f z.2)) (α.look f)

theorem respond_checked (α : Duo (Space F)) (f : Bool) :
    Checked Bit (respond α f) := by
  have use := checkedRight (W:=α.l.Fire × α.r.Fire) (prompt_ok F f)
  exact Checked.pipe use (α.look_checked f)

def answer (α : Duo (Space F)) (z : α.Active × Request) : Run (α.Active × ℕ) :=
  Cost.bind (issueCode.run (brief (z.1.2,z.2))) fun v =>
    branch (ret v.1)
      (fun _ => respond α true (putIssue (α:=α) z.1 v.2))
      (fun _ => respond α false (putIssue (α:=α) z.1 v.2))

theorem answer_checked (α : Duo (Space F)) : Checked Bit (answer α) := by
  have pre : View Bit (fun z : α.Active × Request => (z.1.2,z.2)) :=
    .pair (.snd (.fst .arg)) (.snd .arg)
  have select := Expr.input (.comp pre (brief_ok F)) issueCode.check
  let move := fun z : (α.Active × Request) × Bool × Near.Tier.Request =>
    putIssue (α:=α) z.1.1 z.2.2
  have step : Move Bit move := by
    have take : Move Bit (fun z : (α.Active × Request) × Bool × Near.Tier.Request =>
        (z.1.1.1,z.1.1.2,z.2.2)) :=
      .comp (.split .fst .snd) .assoc
    exact .comp take (.split .arg (publish_move F))
  have cond : Expr Bit (fun z : (α.Active × Request) × Bool × Near.Tier.Request => ret z.2.1) :=
    .value (by certify_cost) (.fst (.snd .arg))
  have call := Checked.branch cond (Checked.input step (respond_checked α true))
    (Checked.input step (respond_checked α false))
  exact Checked.bind select call

def ordinary (α : Duo (Space F)) : Direct.Finder α.Active :=
  ⟨answer α,answer_checked α⟩

end GMP.Epoch
