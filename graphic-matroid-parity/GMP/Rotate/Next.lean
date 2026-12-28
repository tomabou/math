import GMP.Epoch.Serve
import GMP.Dated.Setup
import GMP.Third.Sequence

/-! # Exchanging the roll without copying the registry -/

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

def scroll (F : Thick.Device W Data) : Console.Focus (Space F) (Press.Roll W) :=
  (current F).trans ((Console.Focus.second _ _).trans (Console.Focus.second _ _))

def replaceRoll (z : Space F) (v : Press.Roll W) :=
  (scroll F).join (((scroll F).split z).1,v)

def append (F : Thick.Device W Data) (ask : Shelf.Get W) :
    Posts.Local (Space F) Dispatch.Advance (Bool × Array ℕ) :=
  (scroll F).lift ⟨(Press.send ask).run,(Press.send ask).checked⟩

theorem append_eq (ask : Shelf.Get W) (e : Space F) (d : Dispatch.Advance) :
    let v := (Press.send ask).run (((scroll F).split e).2,d)
    (append F ask).run (e,d) = ((replaceRoll e v.1.1,v.1.2),v.2) := rfl

def Page.write (p : Page F) (roll : Press.Roll W) : Page F :=
  ⟨p.atlas,p.payload.1,p.payload.2.1,p.payload.2.2.1,p.payload.2.2.2.1,roll⟩

theorem replace_eq (p : Page F) (z : Mutable) (q : Near.Tier.Request)
    (roll : Press.Roll W) : replaceRoll (pack p z q) roll = pack (p.write roll) z q := rfl

theorem Valid.write (ok : Valid h u g p e) (roll : Press.Roll W) :
    Valid h u g (p.write roll) (replaceRoll e roll) := by
  have same := ok.desc
  rw [same,replace_eq]
  exact ⟨ok.listed,ok.stamp,ok.seen,rfl,rfl⟩

theorem scroll_eq (ok : Valid h u g (b.page l) e) : ((scroll F).split e).2 = l.roll := by
  rw [ok.desc]
  rfl

def number (e : Space F) := e.2.2.2.2.2.1.1.2.2

theorem number_eq (ok : Valid h u g (b.page l) e) : number e = l.ledger.time := by
  rw [ok.desc]
  rfl

theorem number_view (F : Thick.Device W Data) : View Bit (number (F:=F)) := by
  unfold number
  certify_cost

end GMP.Epoch
