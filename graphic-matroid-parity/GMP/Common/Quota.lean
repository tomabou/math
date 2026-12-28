import GMP.Common.Demand

/-!
# Charging fresh cuts to the two sides of the rectangle
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

namespace Bag

variable {h} (B : h.Bag) {d : ℕ} {r : ℕ → Node n m}

open Scene.Day
variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

theorem low_item (dk : d ≤ k) {i : Cell k}
    (level : h.altitude (Y.sheet.slot i).group (Y.sheet.slot i).step = d) :
    ∃ (c : Fin 2) (z : Fin k), i = .inl (c,z) ∧ z.val+1 = d := by
  have e := (Y.pick_level i).symm.trans (h.degree (Y.pick_read i))
  rw [indexLevel,inAltitude,level,min_eq_left (by omega : d ≤ 2*k+2-d)] at e
  rcases i with ⟨c,u⟩|⟨⟩
  · exact ⟨c,u,rfl,e⟩
  change k+1 = d at e
  omega

def SideNeeds (d i : ℕ) (c : Fin 2) :=
  ∃ (z : Fin k) (J : h.Peak), z.val+1 = d ∧
    (Y.sheet.slot (.inl (c,z))).group = .inl J ∧ (B.next Y).Candidate d J i

theorem side_needs (dk : d ≤ k) (new : i ∈ (B.next Y).demand d \ B.demand d) :
    ∃ c, B.SideNeeds Y d i c := by
  obtain ⟨m,old⟩ := mem_sdiff.mp new
  obtain ⟨J,w⟩ := (B.next Y).demand_iff.mp m
  obtain ⟨u,eq,lv⟩ := B.step_crossed Y (B.new_candidate Y w old) w.paid
  obtain ⟨c,z,rfl,v⟩ := B.low_item Y dk lv
  exact ⟨c,z,J,v,eq,w⟩

theorem one_side {c : Fin 2} (p : B.SideNeeds Y d i c) (q : B.SideNeeds Y d j c) :
    i = j := by
  obtain ⟨z,J,lv,grp,w⟩ := p
  obtain ⟨u,K,v,g,r⟩ := q
  obtain rfl : z = u := Fin.ext (Nat.succ.inj (lv.trans v.symm))
  obtain rfl := Sum.inl.inj (grp.symm.trans g)
  exact w.unique r

theorem two_new (dk : d ≤ k) :
    ((B.next Y).demand d \ B.demand d).card ≤ 2 := by
  let S := (B.next Y).demand d \ B.demand d
  let f : ↥S → Fin 2 := fun i => (B.side_needs Y dk i.property).choose
  have spec (i : ↥S) : B.SideNeeds Y d i.val (f i) := (B.side_needs Y dk i.property).choose_spec
  have inj : Function.Injective f := fun i j e => Subtype.ext
    (B.one_side Y (spec i) (e.symm ▸ spec j))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

end Bag
end GMP.Panels.FrozenChart
