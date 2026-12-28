import GMP.Direct.Read
import GMP.Startup.Opening
import GMP.Near.Atlas.Menu

/-!
# A scalar entry by borrowing the adjacent Schur table

The lower level is read from a single metadata cell. The selected
table returns to its own slot before the procedure answers.
-/

namespace GMP.Direct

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
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

open GMP.Near.Fixed
variable {e f : h.Badge} {u₁ u₂ : Plugs.Units} {q : Delta.Room W} {row : Row n m}

open GMP.Near (Atlas.Desk)
variable {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {M : Near.Markers.Table} {P : Tour.Points}
  {out : Axis.Tape} {shelf : Near.Atlas.Store} {cap : ℕ}

abbrev Adjacent := Near.Atlas.Desk × Axis.Face × Axis.Face

def lower (v : Adjacent) := (Shell.Meta.readAt v.1.2.2.1 v.2.2.1).level

def lowerCode : Formula Bit lower := by fixed_formula

def scalar (v : Adjacent) : Run (Near.Atlas.Desk × Bit) :=
  Cost.bind (lowerCode.run v) fun d => keep v.1 (Near.Atlas.single (v.1,d,v.2))

attribute [local irreducible] Near.Atlas.single
set_option maxHeartbeats 38000 in
theorem scalar_checked : Checked Bit scalar := by
  have pre : Move Bit (fun v : Adjacent × ℕ => (v.1.1,v.2,v.1.2)) := by certify_cost
  have post : Move Bit (fun v : (Near.Atlas.Desk × Near.Pivots.Visit) × Bit =>
    (v.1.1,v.2)) := by certify_cost
  have call := Checked.input pre (Checked.output Near.Atlas.checkedSingle post)
  have done := Checked.bind lowerCode.check call
  unfold scalar GMP.Reduction.ArrayCode.keep at *
  exact done

def entry : Console.Entry Near.Atlas.Desk := ⟨scalar,scalar_checked⟩

noncomputable def singleCost (cap : ℕ) :=
  lowerCode.bounded.choose + EntryList.single_spec.choose * Near.Atlas.fee cap + 1

theorem table_entry (lib : Trail.Valid h L)
    (root : ∃ rot, Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P))
    (primed : EntryList.Primed h M P out ℓ.time shelf)
    (flight : T.Travels true B ℓ) (log : T.Recorded ℓ.time out) (days : ℓ.time ≤ cap) :
    Entries B entry (shelf,h.thinOrigin P) (singleCost cap) := by
  intro e f u₁ u₂ l r level
  have base : ThinBase h P (h.rank f.row) := by
    refine ⟨by have := h.rank_bound e.row; omega,⟨L,lib⟩,?_⟩
    rw [Records.first_tree]
    exact root
  let x : Axis.Face := (e.row.val,u₁)
  let y : Axis.Face := (f.row.val,u₂)
  have left : Attends B true (h.rank f.row+1) false e x :=
    ⟨⟨rfl,l.shows⟩,l.live,level⟩
  have right : Attends B true (h.rank f.row) true f y :=
    ⟨⟨rfl,r.shows⟩,r.live,rfl⟩
  obtain ⟨eq,bill⟩ := EntryList.single_spec.choose_spec primed base flight log left right
  have lvl : lower ((shelf,h.thinOrigin P),x,y) = h.rank f.row := rfl
  change Reads entry (shelf,h.thinOrigin P) (x,y) _ _
  simp only [Reads,entry,scalar,Cost.bind,lowerCode.value,lvl,GMP.Reduction.ArrayCode.keep,eq]
  refine ⟨True.intro,Nat.add_le_add_right (Nat.add_le_add
    (lowerCode.bounded.choose_spec _) (bill.trans (Nat.mul_le_mul_left _ ?_))) _⟩
  exact Nat.add_le_add_right (Time.width_mono (Nat.mul_le_mul_left _ days)) _

end GMP.Direct
