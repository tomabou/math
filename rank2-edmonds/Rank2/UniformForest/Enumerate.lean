import Rank2.UniformForest.Directory
import Rank2.Forest.Component

/-! Executable interval enumeration and its inverse. The same
injection satisfies the old subproblem contracts, which quantify
over all choices of enumeration. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
variable {x : Owners n m} {i j : Fin n} {r s : Fin m}

namespace Book.Valid
variable {d : Book n m} (h : d.Valid) (r : Fin m)

include h in
theorem row_full (k : Fin (d.count r)) : (d.row r k.val).val.isSome := by
  obtain ⟨i,hi,_⟩ := h.specified r k.isLt
  rw [hi]
  rfl

def point (k : Fin (d.count r)) : Fin n :=
  (d.row r k.val).val.get (h.row_full r k)

theorem row_of (k : Fin (d.count r)) :
    (d.row r k.val).val = some (h.point r k) :=
  (Option.some_get _).symm

theorem belongs (k : Fin (d.count r)) : d.owners.get (h.point r k) = some r ∧
    (d.find r (h.point r k)).val = some k.val := by
  obtain ⟨i,hi,ho⟩ := h.specified r k.isLt
  rw [h.row_of] at hi
  obtain rfl := Option.some.inj hi
  exact ho

theorem increasing : StrictMono (h.point r) := by
  intro j k hj
  obtain ⟨hj₁,hj₂⟩ := h.belongs r j
  obtain ⟨hk₁,hk₂⟩ := h.belongs r k
  have ha := Option.some.inj ((h.find_eq hj₁).symm.trans hj₂)
  have hb := Option.some.inj ((h.find_eq hk₁).symm.trans hk₂)
  by_contra hn
  have hd := seen_mono d.owners r.val
    (show (h.point r k).val ≤ (h.point r j).val by omega)
  omega

def embedding : Fin (d.count r) ↪ Fin n := ⟨h.point r,(h.increasing r).injective⟩

theorem occurrence (hi : d.owners.get i = some r) : ∃ k, h.embedding r k = i := by
  have ht : seen d.owners r.val i.val < d.count r := by
    rw [h.count_eq]; exact seen_lt hi i.isLt
  let k := (⟨_,ht⟩ : Fin (d.count r))
  exact ⟨k,Option.some.inj ((h.row_of r k).symm.trans (h.position hi))⟩

open Forest Internal Bundle

theorem covers {s : Support n} (hs : ∀ i, d.owners.get i = some r ↔ s i = true) :
    Covers (h.embedding r) s := by
  intro i
  rw [← hs i]
  exact ⟨h.occurrence r,by rintro ⟨k,rfl⟩; exact (h.belongs r k).1⟩

theorem lookup {s : Support n} (hs : ∀ i, d.owners.get i = some r ↔ s i = true)
    (hi : s i = true) :
    (d.find r i).val = some (Component.locate (h.covers r hs) i hi).val := by
  let k := Component.locate (h.covers r hs) i hi
  have hk : h.point r k = i := Component.locate_eq (h.covers r hs) i hi
  exact (congrArg (fun j => (d.find r j).val) hk.symm).trans (h.belongs r k).2

include h in
theorem cardinal {s : Support n} (hs : ∀ i, d.owners.get i = some r ↔ s i = true) :
    d.count r = Forest.count s := by
  let f := h.embedding r
  let e := Equiv.ofInjective f f.injective
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin] at hc
  rw [hc]
  let g : Set.range f ≃ {i // s i = true} :=
    ⟨fun t => ⟨t.val,(h.covers r hs _).mpr t.property⟩,
     fun t => ⟨t.val,(h.covers r hs _).mp t.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr g,Fintype.card_subtype]
  rfl

end Book.Valid
end Slots
end Rank2.UniformForest
