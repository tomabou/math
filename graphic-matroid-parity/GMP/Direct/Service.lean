import GMP.Direct.Machine

/-! # Exact cost of the public near interface -/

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
variable {F : Family V (numRows n m)}
namespace Machine
variable {M : Machine V} {r₀ t₀ : ℕ}

noncomputable def price (r₀ t₀ : ℕ) :=
  90 + classCost + cost Hues.Private.price t₀ + reporting r₀ 5 + 5

theorem affordable (r₀ t₀ : ℕ) : 90 ≤ price r₀ t₀ := by unfold price; omega

structure Serves (M : Machine V) (B : h.Bag) (F : Family V (numRows n m))
    (r₀ t₀ : ℕ) : Prop where
  lends : Lends h M.scope F
  remove : Removes h M F
  access : ∀ u z, (F u).valid z → Access B M.fields u z r₀ 5
  ordinary : ∀ u r y sel ban, Admissible B u r y sel ban →
    OrdinaryLaw (F u) M.ordinary B u r y sel ban t₀

noncomputable def Serves.book (law : M.Serves B F r₀ t₀) :=
  M.catalog F law.lends law.remove (price r₀ t₀) (affordable r₀ t₀)

theorem Serves.support (law : M.Serves B F r₀ t₀) :
    Dispatch.Supports M.dispatch (B.view true).virtual law.book := by
  refine supports (st:=M.fields) (step:=M.scope.lift query) (plain:=M.ordinary)
    (p:=Hues.Private.price) (C:=law.book) (D:=M.dispatch) (B:=B) (c:=r₀) (d:=5)
    rfl rfl law.access rfl ?_ ?_ ?_ law.ordinary
  · change classCost ≤ price r₀ t₀
    unfold price
    omega
  · change cost Hues.Private.price t₀ + reporting r₀ 5 + 5 ≤ price r₀ t₀
    unfold price
    omega
  intro u r y sel ban msg
  exact law.lends.localStep msg

theorem Serves.probes (law : M.Serves B F r₀ t₀) (lib : Trail.Valid h L)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (P : Tour.Points) (w : W) (u : Front (Row n m)) (enough : r₀+Console.extra ≤ d) :
    (B.view true).ReadsAt (Console.consult W M.fields.entry)
      (Commit.funds law.book u d) (h.stems L a.rows P w) U :=
  contact lib stored P w _ enough (fun z ok => (law.access u z ok).entries)

end Machine
end GMP.Direct
