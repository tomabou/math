import GMP.Rotate.Motion

/-!
# Transporting the directory across a change of date

The caller can keep any subset of the surviving rows. The stamp day
changes once, and the next guard is exactly the new live set.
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

def workCost (n k cap : ℕ) := Press.width k cap true * Tracks.cost (Time.width n)

attribute [local irreducible] Place.fresh Sheet.post

theorem Changed.update (step : Changed b l l' roll ids) (valid : Valid h u g (b.page l) e) :
    let z := successor F (replaceRoll e roll,ids)
    Valid h u u.keep (b.page l') z.1 ∧ z.1.2.1.1 = e.2.1.1 ∧
      z.2 + history cap l' ≤ workCost n k cap + prepCost F n k cap + history cap l + 6 := by
  obtain ⟨next,guard⟩ := valid.stamp.next
  have fixed : e = pack (b.page l) (e.2.1.1,e.2.1.2) e.2.2.1 := valid.desc
  rw [fixed,replace_eq,successor_eq,step.ready]
  refine ⟨⟨valid.listed,next,guard,rfl,rfl⟩,rfl,?_⟩
  have bill : ∀ a d e f : ℕ, a+d+e ≤ f → a+(2+(1+d+1)+1)+1+e ≤ f+6 := by
    intros
    omega
  exact bill _ _ _ _ step.debit

def Advances (b : Place h F ask c cap) (l l' : Sheet h F) (Z : Commit.Positions (Row n m)) :=
  let r := resultAt h ask Z l.roll k
  Changed b l l' r.1.1 r.1.2.2

theorem Place.Good.next (ok : b.Good B l) (free : B.days < cap)
    (Y₀ : (B.view true).Day Z) (paired : Commit.Corridor.Paired (k+1) Z) :
    ∃ l', b.Good (B.next Y₀) l' ∧ l'.route = l.route.arrive B.days Z (B.next Y₀) ∧
      Advances b l l' Z := by
  obtain ⟨_,reg,ed,bound,_⟩ := Printer.last Y₀ paired b.makes ok.localAt
  exact ok.motion free Y₀ reg ed bound

end GMP.Epoch
