import GMP.Direct.Explain

/-! # Separate the two step channels from the ordinary geometric query -/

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
variable {C : Colors.Catalog D.directory (numRows n m)} {st : Fields V} {find : Finder V}
variable {b : Bool} {amount : ℕ}

abbrev Options := ℕ × Bands.Filter × Bands.Filter

def options (v : Console.Sheet × Request) : Options :=
  let pair := Console.pair (v.1,v.2.1)
  let sel := (Cords.option (v.2.2.1,false,pair)).1
  (sel,Bands.pass (sel,false,pair),Bands.pass (sel,true,pair))

def optionsCode : Formula Bit options := by
  fixed_formula [Console.pairCode,Cords.optionCode,Bands.passCode]

noncomputable def optionsAt (B : h.Bag) (r y : Row n m) (sel : ℕ) : Options :=
  (B.purpose r y sel,B.filterAt r y sel false,B.filterAt r y sel true)

theorem Access.options_eq (ok : Access B st u z c d) (msg : B.Inquiry true u r y sel ban) :
    options (st.sheet z,B.inquiry true r y sel ban) = optionsAt B r y sel := by
  obtain ⟨_,_,_,_,state,eq⟩ := ok.ledger
  rw [eq,options,Bag.inquiry]
  dsimp only
  rw [B.ledger_pair state msg.first msg.second msg.same msg.high]
  rfl

theorem forced_step (B : h.Bag) (r y : Row n m) (sel : ℕ) :
    (B.filterAt r y sel true).1 = true := rfl

def OnSide (B : h.Bag) (u : Front (Row n m)) (r y : Row n m)
    (sel : ℕ) (ban : Classes.Ban) (b : Bool) (i : Row n m) :=
  Hit B u r y sel ban i ∧ h.suspended i = b

theorem Found.both {j : ℕ}
    (a : Found (OnSide B u r y sel ban true) 0)
    (b : Found (OnSide B u r y sel ban false) j) : Found (Hit B u r y sel ban) j := by
  rcases a with ⟨_,none⟩|⟨_,_,bad⟩
  · rcases b with ⟨rfl,miss⟩|⟨i,hit,eq⟩
    · refine .inl ⟨rfl,fun i ok => ?_⟩
      cases side : h.suspended i
      · exact miss i ⟨ok,side⟩
      exact none i ⟨ok,side⟩
    exact .inr ⟨i,hit.1,eq⟩
  omega

theorem Found.early {j : ℕ} (a : Found (OnSide B u r y sel ban true) j)
    (nz : j ≠ 0) : Found (Hit B u r y sel ban) j := by
  rcases a with ⟨no,_⟩|⟨i,hit,eq⟩
  · contradiction
  exact .inr ⟨i,hit.1,eq⟩

end GMP.Direct
