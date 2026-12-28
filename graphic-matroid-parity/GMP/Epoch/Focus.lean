import GMP.Epoch.Memory

/-! # Moving one component out of the common registry and restoring it -/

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

def desk (F : Thick.Device W Data) : Focus (Space F) Desk :=
  (Focus.second _ _).trans ((Focus.first _ _).trans (Focus.first _ _))

def portion (F : Thick.Device W Data) : Focus (Space F) (Payload F) :=
  (Focus.second _ _).trans ((Focus.second _ _).trans
    ((Focus.second _ _).trans (Focus.second _ _)))

def current (F : Thick.Device W Data) : Focus (Space F) (Current F) :=
  (portion F).trans ((Focus.second _ _).trans (Focus.second _ _))

def group (U V A B C D E : Type) : Focus (A × U × V × B × (C × D) × E) (((A × B) × C) × D) where
  R := (U × V) × E
  split e :=
    let x := e.2.2.2.2
    (((e.2.1,e.2.2.1),x.2),((e.1,e.2.2.2.1),x.1.1),x.1.2)
  join z :=
    (z.2.1.1.1,z.1.1.1,z.1.1.2,z.2.1.1.2,(z.2.1.2,z.2.2),z.1.2)
  split_ok := by certify_cost
  join_ok := by certify_cost
  restore _ := rfl

def target (F : Thick.Device W Data) : Focus (Space F) Near.Tier.Target :=
  group _ _ _ _ _ _ _

def project (z : Aux F) : Near.Stage.Map := (z.2.2.2.2.1.1.2.1,z.2.2.2.1.1.2.1)

theorem projection (F : Thick.Device W Data) : View Bit (project (F:=F)) := by
  unfold project
  certify_cost

def source (z : Space F) : ℕ × Plugs.Record :=
  (z.2.2.2.2.1.1.1,z.2.2.2.2.1.1.2.1,z.2.2.2.2.2.1.2.2)

def request (e : Space F) := e.2.2.1

def inputs (F : Thick.Device W Data) : Near.Vista.Inputs (Space F) F where
  day := (current F).trans (Focus.first _ _)
  quick := (current F).trans ((Focus.second _ _).trans (Focus.first _ _))
  source := source
  source_ok := by unfold source; certify_cost
  issue := request
  issue_ok := by unfold request; certify_cost
  guard z := Stamp.seen (z.1.2.1.2,z.2)
  guardCode := Formula.focus (h := fun z : Space F × ℕ => (z.1.2.1.2,z.2))
    (by certify_cost) Stamp.seenCode

def access (F : Thick.Device W Data) : Near.Bins.Access (Space F) where
  palette := Hues.access.palette.input (f := fun e : Space F => e.2.1.1.2) (by certify_cost)
  alive z := Hues.access.alive (z.1.2.1.1.2,z.2)
  check := .input (by certify_cost) Hues.access.check

set_option maxHeartbeats 32000 in
theorem names (b : Near.Source 4) (sz : b.2.2.size ≤ numRows n m) :
    Near.Pure.Names b (snap h u g p) (access F) := by
  have nx := Hues.names u b sz
  refine ⟨?_,?_,?_⟩
  · intro e he
    exact nx.active e.2.1.1.2 (show Valid h u g p e from he).listed.color
  · intro e he
    exact nx.color e.2.1.1.2 (show Valid h u g p e from he).listed.color
  intro e he
  exact nx.key e.2.1.1.2 (show Valid h u g p e from he).listed.color

end GMP.Epoch
