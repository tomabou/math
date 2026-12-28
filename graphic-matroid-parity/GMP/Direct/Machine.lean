import GMP.Direct.Lend

/-! # The shared directory and its physical edits -/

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

structure Machine (V : Type) where
  scope : Console.Focus V Desk
  fields : Fields V
  names : fields.color = scope.lift tint
  ordinary : Finder V
  erase : Code (V × Dispatch.Delete) V
  write : Code (V × Dispatch.Advance) V

namespace Machine
variable (M : Machine V)

def directory : Dispatch.Directory V where
  seek := seek (search M.fields (M.scope.lift query) M.ordinary) M.fields.report
  erase := M.erase
  merge := edit M.scope ⟨Hues.merge,Hues.merge_checked⟩
  insert := ⟨fun z => ret z.1,by certify_cost⟩
  advance := M.write
  dispose := ⟨fun z => ret z.1,by certify_cost⟩

def dispatch : Dispatch.Service V := ⟨M.directory,M.fields.select⟩

variable {M}

private theorem pay_edit {a b c d e f : ℕ}
    (fee : d + b ≤ a + 80) (bal : e + (c+a) ≤ f + (c+b)) : d + e ≤ f + 80 := by omega

theorem change (ok : Lends h M.scope F) (ready : (F u).valid z)
    (shrinks : u.Refines v₁) (same : u.keep = v₁.keep)
    (fresh : Hues.Valid v₁ g)
    (bill : d + Hues.bank v₁ g ≤ Hues.bank u (M.scope.split z).2.2 + 80) :
    let w := put M.scope z ((M.scope.split z).2.1,g)
    (F v₁).valid w ∧ d + (F v₁).credit w ≤ (F u).credit z + 80 := by
  have prv := ok.visible _ _ ready
  have now := Hues.Private.later prv.roster shrinks
  obtain ⟨live,paid⟩ :=
    ok.replace _ _ ready _ shrinks same (_,g) ⟨now,fresh⟩
  refine ⟨live,?_⟩
  exact pay_edit (c := Hues.Private.bank (M.scope.split z).2.1) bill paid

variable (M) (F)

def Removes (h : FrozenChart G s t k a) (M : Machine V) (F : Family V (numRows n m)) :=
  ∀ u z, (F u).valid z → ∀ i, u.keep i = true →
    let r := M.erase.run (z,h.rank i,i.val)
    (F (u.erase i)).valid r.1 ∧ r.2+(F (u.erase i)).credit r.1 ≤ (F u).credit z + 90

def catalog (ok : Lends h M.scope F) (off : Removes h M F) (price : ℕ) (fee : 90 ≤ price) :
    Colors.Catalog M.dispatch.directory (numRows n m) where
  level := h.rank
  valid u := (F u).valid
  credit u := (F u).credit
  price := price
  remove := by
    intro u z ready i live
    obtain ⟨valid,paid⟩ := off u z ready i live
    exact ⟨valid,paid.trans (Nat.add_le_add_left fee _)⟩
  combine := by
    intro u z ready i j req _
    obtain ⟨fresh,bill⟩ := (ok.visible _ _ ready).color.merge req.2.2 (h.rank i)
    obtain ⟨valid,paid⟩ := change ok ready (u.refines_join i j) rfl fresh bill
    exact ⟨valid,paid.trans (Nat.add_le_add_left (by omega) _)⟩

end Machine
end GMP.Direct
