import GMP.Epoch.Twin

/-! # The resident diagrams and their potential -/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}
variable {a : Duo E} {S R : Snapshot E} {v : Values} {e : E}
  {x y : Batch 4} {U V : Menu × Menu}
  {z : a.Active} {w : a.Ready}

def ResidentPair (a : Duo E) (x y : Batch 4) (l : a.l.File) (r : a.r.File) :=
  Resident a.l.p a.l.rates x a.l.C (a.l.amount x) l ∧
  Resident a.r.p a.r.rates y a.r.C (a.r.amount y) r

structure Stock (a : Duo E) (x y : Batch 4) where
  l : a.l.File
  r : a.r.File
  ok : ResidentPair a x y l r

namespace Stock

variable (o : Stock a x y)

def Hot (S : Snapshot E) (U : Menu × Menu) (v : Values) (z : a.Active) :=
  o.l.hot a.l.p a.l.rates x S U.1 v z.1.1 z.2 ∧
  o.r.hot a.r.p a.r.rates y S U.2 v z.1.2 z.2

def Cold (S : Snapshot E) (U : Menu × Menu) (w : a.Ready) :=
  o.l.cold a.l.p x S U.1 w.1.1 w.2 ∧ o.r.cold a.r.p y S U.2 w.1.2 w.2

def credit (v : Values) (z : a.Active) :=
  o.l.active a.l.rates v z.1.1 + o.r.active a.r.rates v z.1.2

def saved (w : a.Ready) :=
  o.l.stored a.l.rates w.1.1 + o.r.stored a.r.rates w.1.2

variable {o}

theorem Hot.valid (h : o.Hot S U v z) : S.valid z.2 := Frame.hot_valid h.1
theorem Cold.valid (h : o.Cold S U w) : S.valid w.2 := Frame.cold_valid h.1

theorem Hot.update (h : o.Hot S U v z) (step : Changes S R) (ok : R.valid e) :
    o.Hot R U v (z.1,e) :=
  ⟨Frame.hot_update h.1 step ok,Frame.hot_update h.2 step ok⟩

theorem Cold.update (h : o.Cold S U w) (step : Changes S R) (ok : R.valid e) :
    o.Cold R U (w.1,e) :=
  ⟨Frame.cold_update h.1 step ok,Frame.cold_update h.2 step ok⟩

attribute [local irreducible] endEpoch beginEpoch probe

private theorem gain {a b c d e f : ℕ} (l : a+b ≤ c+1) (r : d+e ≤ f+1) :
    a+d+1+(b+e) ≤ c+f+3 := by omega

theorem Hot.freeze (h : o.Hot S U v z) :
    let q := a.freeze z
    q.1.2 = z.2 ∧ o.Cold S U q.1 ∧ q.2+o.saved q.1 ≤ o.credit v z+3 := by
  obtain ⟨left,live,bill⟩ := o.ok.1.end_spec h.1
  obtain ⟨right,work,charge⟩ := o.ok.2.end_spec h.2
  have eq := both_eq (l := a.l.stop) (r := a.r.stop) (x := z.1.1) (z := z.1.2)
    (e := z.2) left right
  dsimp only [Duo.freeze]
  rw [eq]
  exact ⟨rfl,⟨live,work⟩,gain bill charge⟩

end Stock

end GMP.Epoch
