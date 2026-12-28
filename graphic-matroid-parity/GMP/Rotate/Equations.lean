import GMP.Rotate.Writer

/-! # The exact branches and time of the write operation -/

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

attribute [local irreducible] successor activate freeze

theorem finish_eq (z : α.Active) (ids : Array ℕ) (same : (α.freeze z).1.2 = z.2) :
    let t := α.freeze z
    let w := successor F (z.2,ids)
    let v := α.activate (number w.1,t.1.1,w.1)
    α.finish (z,ids) = (v.1,t.2+(w.2+v.2+1)+1) := by
  simp only [finish,Cost.bind,frame,same,resume]

def carry (z : α.Active) (roll : Press.Roll W) : α.Active :=
  (z.1,replaceRoll z.2 roll)

def during (h : FrozenChart G s t k a) (ask : Shelf.Get W) (Z : Commit.Positions (Row n m))
    (roll : Press.Roll W) (z : α.Active) (d : ℕ) :=
  α.carry z (wordAt h ask Z roll d)

variable {α}

theorem before (ok : Valid h u g (b.page l) st.2)
    (Z : Commit.Positions (Row n m)) : α.during h ask Z l.roll st 0 = st := by
  change (st.1,replaceRoll st.2 l.roll) = st
  rw [← scroll_eq ok,replaceRoll,Prod.mk.eta,(scroll F).restore]

attribute [local irreducible] finish

theorem early (z : α.Active) (ask : Shelf.Get W)
    (h : FrozenChart G s t k a) (Z : Commit.Positions (Row n m))
    (roll : Press.Roll W) (i : ℕ) (bits : Array Bool)
    (no : (resultAt h ask Z roll i).1.2.1 = false) :
    (α.writer ask).run (α.during h ask Z roll z i,Commit.descriptor (h.book bits) Z i) =
      (α.during h ask Z roll z (i+1),(resultAt h ask Z roll i).2+2) := by
  rw [Printer.same_descriptor]
  have same : ((scroll F).split (α.during h ask Z roll z i).2).2 = wordAt h ask Z roll i := rfl
  unfold resultAt at no
  simp only [writer,advance,Cost.bind,frame,append_eq,same,no,branch,ret,
    Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_assoc]
  rfl

theorem last (z : α.Active) (ask : Shelf.Get W)
    (h : FrozenChart G s t k a) (Z : Commit.Positions (Row n m))
    (roll : Press.Roll W) (bits : Array Bool)
    (yes : (resultAt h ask Z roll k).1.2.1 = true) :
    let w := resultAt h ask Z roll k
    let y := α.finish (α.carry z w.1.1,w.1.2.2)
    (α.writer ask).run (α.during h ask Z roll z k,Commit.descriptor (h.book bits) Z k) =
      (y.1,w.2+(y.2+1)+1) := by
  rw [Printer.same_descriptor]
  have same : ((scroll F).split (α.during h ask Z roll z k).2).2 = wordAt h ask Z roll k := rfl
  unfold resultAt at yes
  simp only [writer,advance,Cost.bind,frame,append_eq,same,yes,branch,ret,
    ite_true,Nat.zero_add]
  rfl

end Duo

end GMP.Epoch
