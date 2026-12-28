import GMP.Panels.BagExchange

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

noncomputable def height (J : h.Peak) := h.base J.val + B.count (.inl J)

theorem height_target (J : h.Peak) : B.height J = h.target J.val B.proposal := by
  rw [height,B.count_at,h.peak_part]
  rfl

def HeadAt (J : h.Peak) (x : Node n m) :=
  ∃ i, (B.log.slot i).group = .inl J ∧ (B.log.slot i).step = B.count (.inl J) ∧
    (B.log.slot i).key = some x

theorem head_of (used : 0 < B.count (.inl J)) : ∃ x, B.HeadAt J x := by
  obtain ⟨i,g,e⟩ := B.log.tallest used
  have top : (B.log.slot i).step = B.log.height (B.log.slot i).group := by
    rw [g]
    exact e
  obtain ⟨x,key,_,_⟩ := Draft.named (B.reg.exposed top) g
  exact ⟨x,i,g,e,key⟩

theorem head_unique (first : B.HeadAt J x) (other : B.HeadAt J y) : x = y := by
  obtain ⟨i,g,ht,e⟩ := first
  obtain ⟨j,g',ht',e'⟩ := other
  obtain rfl : i = j := B.reg.occupied (g.trans g'.symm) (ht.trans ht'.symm)
  exact Option.some.inj (e.symm.trans e')

theorem head_info (head : B.HeadAt J x) :
    h.scanned J (B.count (.inl J)) x ∧
    part h.group B.proposal (.inl J) = h.active J.val x := by
  obtain ⟨i,g,e,key⟩ := head
  have top : (B.log.slot i).step = B.log.height (B.log.slot i).group := by
    rw [g]
    exact e
  obtain ⟨y,z,sc,localQ⟩ := Draft.named (B.reg.exposed top) g
  obtain rfl : y = x := Option.some.inj (z.symm.trans key)
  have atTop := B.reg.part_at top
  rw [g,localQ] at atTop
  exact ⟨e ▸ sc,atTop⟩

noncomputable def anchor (J : h.Peak) (used : 0 < B.count (.inl J)) :=
  (B.head_of used).choose

theorem head (used : 0 < B.count (.inl J)) : B.HeadAt J (B.anchor J used) :=
  (B.head_of used).choose_spec

theorem head_pos (head : B.HeadAt J x) : 0 < B.count (.inl J) := by
  obtain ⟨i,_,e,_⟩ := head
  exact e ▸ (B.log.slot i).live.2.1

theorem anchor_at (used : 0 < B.count (.inl J)) :
    part h.group B.proposal (.inl J) = h.active J.val (B.anchor J used) :=
  (B.head_info (B.head used)).2

theorem scanned_anchor (used : 0 < B.count (.inl J)) :
    h.scanned J (B.count (.inl J)) (B.anchor J used) :=
  (B.head_info (B.head used)).1

end Bag
end GMP.Panels.FrozenChart

