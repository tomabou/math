import GMP.Panels.KeyLead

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


/-- The exposed ends of the private chains, including the sources. -/
abbrev Rim := h.Port B.proposal B.spent

noncomputable def endpoint : B.Rim → h.Terminal
  | .inl u => h.inlet u.val 1
  | .inr (.inl u) => h.outlet u.val (h.lengths B.proposal u.val) (h.last u.val B.proposal)
  | .inr (.inr z) => h.supply z.val

noncomputable def portRow (v : B.Rim) := h.row B.proposal B.spent v

noncomputable def region (v : B.Rim) := h.scope B.proposal B.spent v

theorem length_count (g : h.Group) : h.lengths B.proposal g = B.count g :=
  (B.count_at g).symm

theorem positive {g} (live : 0 < h.lengths B.proposal g) : 0 < B.count g :=
  (B.length_count g) ▸ live

noncomputable def indexAt : B.Rim → Node n m
  | .inl u => h.first u.val
  | .inr (.inl ⟨.inl J,live⟩) => B.anchor J (B.positive live)
  | .inr (.inl ⟨.inr p,_⟩) => .inl (p.val,true)
  | .inr (.inr z) => unitRow _ _ z.val

noncomputable def testRow : B.Rim → SignalSpace n m
  | .inr (.inl ⟨.inl J,_⟩) => h.weight J.val B.proposal
  | v => B.portRow v

noncomputable def gauge (v : B.Rim) := h.age (B.endpoint v)

noncomputable def scale (C : SignalSpace n m) (z : h.Terminal) (v : B.Rim) :=
  if B.gauge v = h.age z then C (B.indexAt v) else 0

variable {v w : B.Rim}

theorem rim_busy {l : 0 < h.lengths B.proposal (.inl J)} :
    B.gauge (.inr (.inl ⟨.inl J,l⟩)) = B.height J := by
  have step := B.positive l
  change h.birth (.inl J) + (h.lengths B.proposal (.inl J)-1) + 1 = _
  rw [h.peak_birth,B.length_count,height]
  omega

theorem room (m : x ∈ B.region v) : x ∈ B.W :=
  (mem_sdiff.mp (h.scope_sub m)).1


end Bag
end GMP.Panels.FrozenChart

