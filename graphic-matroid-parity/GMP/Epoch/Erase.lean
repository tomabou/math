import GMP.Epoch.Focus

/-! # Charged deletion, including the update of the day stamp -/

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

def discard (x : Mutable × Dispatch.Delete) : Run Mutable :=
  Cost.bind (frame Hues.erase ((x.1.1.1,x.1.2,x.2.2),x.1.1.2,x.2)) fun y =>
    frame Stamp.erase ((y.1.1,y.2),y.1.2)

theorem discard_checked : Checked Bit discard := by
  unfold discard
  certify_cost [Hues.erase_checked,Stamp.erase_checked]

def erase (z : Space F × Dispatch.Delete) : Run (Space F) :=
  let t := frame discard ((z.1.1,z.1.2.2),z.1.2.1,z.2)
  ((t.1.1.1,t.1.2,t.1.1.2),t.2)

theorem erase_checked (F : Thick.Device W Data) : Checked Bit (erase (F:=F)) := by
  unfold erase
  certify_cost [discard_checked]

def swap (z : Space F) (x : Mutable) : Space F := (z.1,x,z.2.2)

def rewriteDesk (z : Space F) (a : Desk) : Space F := swap z (a,z.2.1.2)

theorem Valid.replace (ok : Valid h u g p e) (stable : u.keep = v₁.keep)
    {a : Desk} (new : Listed h v₁ a) : Valid h v₁ g p (rewriteDesk e a) :=
  ⟨new,ok.stamp.swap stable,ok.seen,ok.first,ok.later⟩

theorem Valid.discard (ok : Valid h u g p e) (live : u.keep i = true) :
    let x := erase (e,h.rank i,i.val)
    Valid h (u.erase i) g p x.1 ∧
      x.2 + Direct.bank (u.erase i) x.1.2.1.1 ≤ Direct.bank u e.2.1.1 + 90 := by
  obtain ⟨fresh,bill⟩ := ok.listed.color.erase live (h.rank i)
  have lst := Hues.Private.later ok.listed.roster (u.refines_erase i)
  refine ⟨⟨⟨lst,fresh⟩,ok.stamp.erase i,ok.seen.erase ok.stamp live,ok.first,ok.later⟩,?_⟩
  dsimp only [erase,discard,frame,Cost.bind,Direct.bank,Stamp.erase_cost]
  have sum : ∀ a b c d : ℕ, b+c ≤ d+80 → b+3+1+(a+c) ≤ a+d+90 := by intros; omega
  exact sum _ _ _ _ bill

def mask (N : ℕ) (x : Stamp.Store) : Fin N → Bool := fun i => Stamp.seen (x,i.val)
def flag (g : Row n m → Bool) (j : ℕ) := if h : j < numRows n m then g ⟨j,h⟩ else false

theorem Valid.mask (ok : Valid h u g p e) :
    Epoch.mask (numRows n m) e.2.1.2 = g := funext ok.seen

theorem Valid.active (ok : Valid h u g p e) (j : ℕ) (live : (snap h u g p).active j) :
    flag g j = true := by
  obtain ⟨i,rfl,kept⟩ := live
  rw [flag,dite_eq_left i.isLt]
  exact ok.stamp.kept ok.seen kept

end GMP.Epoch
