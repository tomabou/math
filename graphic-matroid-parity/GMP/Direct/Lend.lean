import GMP.Direct.Palette

/-!
# Lending the step lists to a query

A successful edit may coarsen the color partition. The two search
tables remain in place. The change of credit is confined to the
step lists and the palette, even for an empty search.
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
variable {C : Colors.Catalog D.directory (numRows n m)} {st : Fields V} {find : Finder V}
variable {b : Bool} {amount : ℕ}
variable {step : Small V} {plain : Finder V}
variable {ctx : Account V}
open GMP.Hues.Private (Roster Desk)
variable {v₁ : Front (Row n m)} {a₀ : Desk} {scope : Console.Focus V Desk}
  {g : Hues.State} {roster : Roster}

abbrev Family (V : Type) (N : ℕ) := Front (Fin N) → Account V

def put (scope : Console.Focus V Desk) (z : V) (a : Desk) : V :=
  scope.join ((scope.split z).1,a)

structure Lends (h : FrozenChart G s t k a)
    (scope : Console.Focus V Desk) (F : Family V (numRows n m)) : Prop where
  visible : ∀ u z, (F u).valid z → Listed h u (scope.split z).2
  replace : ∀ u z, (F u).valid z → ∀ v, u.Refines v → u.keep = v.keep → ∀ a, Listed h v a →
    (F v).valid (put scope z a) ∧
    (F v).credit (put scope z a) + bank u (scope.split z).2 ≤ (F u).credit z + bank v a

variable {F : Family V (numRows n m)}

theorem Lends.localStep (ok : Lends h scope F) (msg : B.Inquiry true u r y sel ban) :
    StepLaw (F u) (scope.lift query) B u r y sel ban Hues.Private.price := by
  intro b eq z ready
  have old := ok.visible u z ready
  obtain ⟨live,hit,bill⟩ := stepLaw msg b eq _ old
  obtain ⟨here,inc⟩ := ok.replace _ _ ready _ (Front.Refines.refl _) rfl _ live
  simp only [Account.Paid,Console.Focus.lift,frame]
  refine ⟨here,hit,?_⟩
  dsimp only [put] at inc
  dsimp only [palette] at bill
  omega

theorem Lends.color (ok : Lends h scope F) (ready : (F u).valid z) (i : Row n m) :
    Reads (scope.lift tint) z i.val (u.tint i).val 5 :=
  scope.reads rfl ((ok.visible _ _ ready).tint i)

def edit (scope : Console.Focus V Desk) (f : Code (Hues.State × X) Hues.State) :
    Code (V × X) V where
  run z :=
    let y := scope.split z.1
    let w := frame f.run ((y.1,y.2.1),y.2.2,z.2)
    (scope.join (w.1.1.1,w.1.1.2,w.1.2),w.2)
  checked := by
    have pre : Move Bit (fun z : V × X =>
        (((scope.split z.1).1,(scope.split z.1).2.1),(scope.split z.1).2.2,z.2)) :=
      .comp (.split scope.split_ok .arg) (.comp (.split .unassoc .arg) .assoc)
    have post := Move.comp (Move.assoc (F := Bit) (X := scope.R) (Y := Roster)
      (Z := Hues.State)) scope.join_ok
    have use := Checked.input pre (Checked.output (.frame f.checked) post)
    exact use

end GMP.Direct
