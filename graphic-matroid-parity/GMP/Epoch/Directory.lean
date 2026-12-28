import GMP.Epoch.Page

/-! # The same physical service handles entries, selection and edits -/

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
variable {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z₀ : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z₀}

attribute [local irreducible] FrozenChart.charts

abbrev Writer (α : Duo (Space F)) := Code (α.Active × Dispatch.Advance) α.Active

namespace Duo

variable (α)

def lens : Focus α.Active (Space F) := Focus.second _ _
def principal : Focus α.Active Desk := α.lens.trans (desk F)
def adjacent : Focus α.Active Near.Atlas.Desk :=
  α.lens.trans ((target F).trans (Focus.first _ _))

def table (z : α.Active) := z.2.2.2.2.2.2.2.2.2.2.2.2

def fields : Direct.Fields α.Active where
  record z := (source z.2).2
  sheet z := Console.sheet (table α z)
  has_record := .snd (.comp (.snd .arg) (inputs F).source_ok)
  has_sheet := .comp (p := table α) (by unfold table; certify_cost) Console.sheet_view
  color := α.principal.lift Direct.tint
  entry := α.adjacent.lift Direct.entry

def drop : Code (α.Active × Dispatch.Delete) α.Active :=
  ⟨fun z => frame erase (z.1.1,z.1.2,z.2),by
    have run := Checked.input (Move.assoc (F:=Bit) (X:=α.l.Fire × α.r.Fire)
      (Y:=Space F) (Z:=Dispatch.Delete)) (.frame (erase_checked F))
    exact run⟩

def machine (edit : Writer α) : Direct.Machine α.Active :=
  ⟨α.principal,α.fields,rfl,ordinary α,α.drop,edit⟩

variable {α}

set_option maxHeartbeats 30000

theorem read_entry (ok : b.Good B l) (view : Valid h u g (b.page l) st.2) :
    Direct.Entries (V:=α.Active) B α.fields.entry st (Direct.singleCost cap) := by
  have eq : (α.adjacent.split st).2 = (l.atlas,h.thinOrigin b.point) := by
    change ((st.2.1,st.2.2.2.2.1),st.2.2.2.2.2.1.1) = _
    rw [view.desc]
    rfl
  intro _ _ _ _ left right lev
  have res := α.adjacent.reads eq
    (Direct.table_entry b.lib b.base.first ok.primed ok.flight ok.recorded ok.time left right lev)
  exact res

theorem access (ok : b.Good B l) (ref : (B.view true).initial.Refines u)
    (view : Valid h u g (b.page l) st.2) :
    Direct.Access (V:=α.Active) B α.fields u st (Direct.singleCost cap) 5 := by
  refine ⟨ref,⟨W,ask,c,l.roll.2.2.2,ok.localAt.2.2.2,?_⟩,
    ⟨b.library,b.store,b.lib,b.stored,?_⟩,?_,read_entry (α:=α) (st:=st) ok view⟩
  · change Console.sheet (table α st) = _
    unfold table
    rw [view.desc]
    rfl
  · change (source st.2).2 = _
    rw [view.desc]
    rfl
  intro i
  have eq : (α.principal.split st).2 = st.2.2.1.1 := rfl
  have r := α.principal.reads eq (view.listed.tint i)
  exact r

end Duo

end GMP.Epoch
