import GMP.Epoch.Link

/-!
# A single account for both diagrams and the live directory

The mask in the credit is recovered from the actual timestamp array.
No selection of a proof witness affects the amount of stored credit.
-/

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
variable {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}

def pending (B : h.Bag) (l : Sheet h F) (o : Stock α x₁ x₂) (lk : Link b α x₁ x₂ rate)
    (u : Front (Row n m)) (z : α.Active) :=
  (B.view true).initial.Refines u ∧ ∃ g, Guard B g ∧
    o.Hot (snap h u g (b.page l)) (menus l x₁ x₂) (lk.values l g) z

noncomputable def balance (l : Sheet h F) (o : Stock α x₁ x₂) (lk : Link b α x₁ x₂ rate)
    (fund : ℕ) (u : Front (Row n m)) (z : α.Active) :=
  fund + o.credit (lk.values l (mask (numRows n m) z.2.2.1.2)) z + Direct.bank u z.2.2.1.1

noncomputable def family (B : h.Bag) (l : Sheet h F) (o : Stock α x₁ x₂)
    (lk : Link b α x₁ x₂ rate) (fund : ℕ) : Direct.Family α.Active (numRows n m) :=
  fun u => ⟨pending B l o lk u,balance l o lk fund u⟩

namespace Stock.Hot

variable (hot : o.Hot (snap h u g (b.page l)) (menus l x₁ x₂) (lk.values l g) st)
include hot

theorem view : Valid h u g (b.page l) st.2 := hot.valid

theorem charged (fund : ℕ) :
    balance l o lk fund u st =
      fund + o.credit (lk.values l g) st + Direct.bank u st.2.2.1.1 := by
  rw [balance,hot.view.mask]

theorem edit {z : Space F} (ref : u.Refines v₁)
    (fresh : Valid h v₁ g (b.page l) z) :
    o.Hot (snap h v₁ g (b.page l)) (menus l x₁ x₂) (lk.values l g) (st.1,z) :=
  hot.update (changes ref) fresh.mem

end Stock.Hot

end GMP.Epoch
