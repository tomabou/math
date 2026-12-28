import GMP.Direct.Check

/-! # The checked combination answers every admissible inquiry -/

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
variable {step : Small V} {plain : Finder V} {t : ℕ}
variable {ctx : Account V}

theorem located (correct : options (st.sheet z,B.inquiry true r y sel ban) = optionsAt B r y sel)
    (h₁ : StepLaw ctx step B u r y sel ban p)
    (h₂ : OrdinaryLaw ctx plain B u r y sel ban t) (ok : ctx.valid z) :
    ctx.Paid (cost p t) (Hit B u r y sel ban) z
      ((search st step plain).run (z,B.inquiry true r y sel ban)) := by
  let q := B.inquiry true r y sel ban
  let o := optionsAt B r y sel
  let x := step.run (z,h.rank r-1,true,B.filterAt r y sel true,ban)
  let v := resume step plain ((q,o),x.1)
  have run : (search st step plain).run (z,q) =
      (v.1,(optionsCode.run (st.sheet z,q)).2+(x.2+v.2+1)+1) := by
    simp only [search,choose,Cost.bind,Fields.options,optionsCode.value,q,correct,frame]
    rfl
  have s : ctx.Paid p (OnSide B u r y sel ban true) z x :=
    h₁ true (forced_step B r y sel) z ok
  have second : ctx.Paid (p+t+3) (Hit B u r y sel ban) x.1.1 v :=
    resumed h₁ h₂ s.1 s.2.1
  change ctx.Paid _ _ _ ((search st step plain).run (z,q))
  rw [run]
  refine ⟨second.1,second.2.1,?_⟩
  have := optionsCode.bounded.choose_spec (st.sheet z,q)
  have := s.2.2
  have := second.2.2
  dsimp only [cost]
  omega

def account (C : Colors.Catalog D.directory (numRows n m)) (u : Front (Row n m)) :
    Account V := ⟨C.valid u,C.credit u⟩

theorem supports (choice : D.classify = st.select)
    (service : D.directory.seek = seek (search st step plain) st.report)
    (access : ∀ u z, C.valid u z → Access B st u z c d) (lev : C.level = h.rank)
    (classPay : classCost ≤ C.price) (pay : cost p t + reporting c d + 5 ≤ C.price)
    (localStep : ∀ u r y sel ban, B.Inquiry true u r y sel ban →
      StepLaw (account C u) step B u r y sel ban p)
    (physical : ∀ u r y sel ban, Admissible B u r y sel ban →
      OrdinaryLaw (account C u) plain B u r y sel ban t) :
    Dispatch.Supports D (B.view true).virtual C := by
  refine verified choice service access lev classPay pay ?_
  intro u r y sel ban msg z ok
  exact located ((access u z ok).options_eq msg.1)
    (localStep _ _ _ _ _ msg.1) (physical _ _ _ _ _ msg) ok

end GMP.Direct
