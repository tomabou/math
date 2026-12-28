import GMP.Epoch.Erase
import GMP.Hues.Reference

/-! # The two upper faces, original row reference and direction bit -/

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

abbrev Brief := ℕ × Plugs.Record × Hues.State × Dispatch.Request

def assemble (z : Brief × ℕ) : Bool × Near.Tier.Request :=
  let q := z.1.2.2.2
  let r := z.1.2.1
  (InitialRank.forward q.1.1,(z.1.1,q.1.1),
    (q.2.1,Console.face (r,false,q.1.2.1),Console.face (r,false,q.1.2.2)),z.2)

def assembleCode : Formula Bit assemble := by
  unfold assemble InitialRank.forward
  fixed_formula [Console.faceCode]

def issue (z : Brief) :=
  assemble (z,(Hues.reference (z.2.2.1,z.2.2.2.2.2)).1)

def issueCode : Formula Bit issue :=
  (Formula.focus (h:=fun z : Brief => (z.2.2.1,z.2.2.2.2.2)) (by certify_cost)
    (Formula.lift Hues.reference_expr)).save assembleCode

def brief (z : Space F × Dispatch.Request) : Brief :=
  (z.1.2.2.2.2.2.1.1.1,(source z.1).2,z.1.2.1.1.2,z.2)

theorem brief_ok (F : Thick.Device W Data) : View Bit (brief (F:=F)) := by
  unfold brief source
  certify_cost

def publish (z : Space F) (r : Near.Tier.Request) : Space F :=
  (z.1,z.2.1,r,z.2.2.2)

theorem publish_move (F : Thick.Device W Data) :
    Move Bit (fun z : Space F × Near.Tier.Request => publish z.1 z.2) := by
  unfold publish
  certify_cost

theorem Valid.publish (a : Valid h u g p e) (r : Near.Tier.Request) :
    Valid h u g p (Epoch.publish e r) :=
  ⟨a.listed,a.stamp,a.seen,a.first,a.later⟩

theorem found (ok : Near.Union.Result (Near.Tier.target B u r y sel ban) j) :
    Direct.Found (Direct.OnSide B u r y sel ban false) j := by
  by_cases zero : j = 0
  · subst j
    refine .inl ⟨rfl,?_⟩
    rintro i ⟨⟨perm,hit⟩,ext⟩
    exact ok i.val ⟨i,rfl,perm,ext,hit⟩
  rw [Near.Union.Result,ite_eq_right zero] at ok
  obtain ⟨i,eq,perm,ext,hit⟩ := ok
  exact .inr ⟨i,⟨⟨perm,hit⟩,ext⟩,by omega⟩

theorem Valid.ref (ok : Valid h u g p e) (ban : Classes.Ban) :
    let j := (Hues.reference (e.2.1.1.2,ban)).1
    j ≤ (snap h u g p).references ∧
      ∀ i : Row n m, Near.Aggregate.available (snap h u g p) j i.val ↔ Posts.Permitted u ban i :=
  let r := ok.listed.color.reference ban
  ⟨r.1,r.2.1⟩

end GMP.Epoch
