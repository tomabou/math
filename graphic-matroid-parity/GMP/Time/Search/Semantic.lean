import GMP.Time.Search.Arguments

/-!
# Reference updates at first live keys

The semantic guards use the complete ordered slot grid. A physical
device will need a witness only for its first currently live key.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Ordered

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

abbrev lowerGrid (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (k : ℕ) :=
  Ordered.grow (machine A s) (valid A s) k

abbrev upperGrid (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (k : ℕ) :=
  Ordered.join (machine A s) (valid A s) k

abbrev both (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (t : State (Node n m) Bit)
    (x y : Node n m) := (machine A s).edge t x ((config A s).mate y)

theorem discovery_eq
    (p : (machine A s).vl t k i = some x) (r : (machine A s).input j = some y)
    (u : (machine A s).unseen t y = true) (hit : (machine A s).edge t x y = true) :
    (lowerGrid A s k).act (growKey i j) t =
      .done ((config A s).discover t k x y (both A s t x y)) := by
  change (machine A s).growOne k i j t = _
  simp only [Model.growOne,p,r,u,hit]
  rfl

theorem inspection_eq
    (p : (machine A s).vl t h i = some x) (r : (machine A s).vl t (2*k+1-h) j = some y)
    (hit : (machine A s).edge t x y = true) (sep : (machine A s).separate t x y = true) :
    (upperGrid A s k).act (joinKey h i j) t =
      if (machine A s).sameRoot t x y then .done ((config A s).merge t k x y)
      else .hit t k x y := by
  change (machine A s).inspectOne k h i j t = _
  simp only [Model.inspectOne,p,r,hit,sep]
  rfl

theorem merge_at (r : (machine A s).Grown (valid A s) k t)
    (first : (upperGrid A s k).First t (joinKey h i j))
    (p : (machine A s).vl t h i = some x) (v : (machine A s).vl t (2*k+1-h) j = some y)
    (hit : (machine A s).edge t x y = true) (sep : (machine A s).separate t x y = true)
    (same : (machine A s).sameRoot t x y = true) :
    (config A s).MergeScan t k x y := by
  have g := inspecting r first
  obtain ⟨lo,hi,e⟩ := first.1
  obtain ⟨wi,wj,_⟩ := r.fits.edge _ _ _ _ e
  exact ⟨h,i,j,⟨⟨Change.ready r.good,r.fits,r.edge,r.free⟩,g.cursor⟩,
    lo,hi,wi,wj,p,v,hit,sep,same⟩

theorem fork_at (scan : (config A s).MergeScan t k x y) :
    ∃ f, t.fork x y = some f := by
  have old := (scan.contacts (bank _ _)).1
  have hx := scan.step.ready.good.2.2.1.paths _ old
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same⟩ := scan
  exact State.fork_some (by simpa [Config.model,Config.interface] using same) hx

end GMP.Search.Change.Core
