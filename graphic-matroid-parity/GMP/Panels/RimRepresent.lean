import GMP.Panels.RimEquation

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

variable {v w : B.Rim}


abbrev Slot := Fin B.days × Scene.Day.Cell k
abbrev Position := UMP.Shell.Chain.V B.Slot (Fin B.days × Fin 2)

theorem last_match (i : B.Slot)
    (top : (B.log.slot i).step = B.count (B.log.slot i).group) :
    (B.log.slot i).signal = h.last (B.log.slot i).group B.proposal := by
  rw [B.reg.signal top]
  change h.last (B.log.slot i).group (part h.group B.proposal (B.log.slot i).group) = _
  rcases (B.log.slot i).group with J|p
  · exact h.projected_part J B.proposal
  rfl

theorem final_link (i : B.Slot) (l : 0 < h.lengths B.proposal g)
    (eq : (B.log.slot i).group = g) (top : (B.log.slot i).step = B.count g) :
    (B.log.slot i).output = B.endpoint (.inr (.inl ⟨g,l⟩)) := by
  subst g
  rw [Draft.output,B.last_match i top,top,endpoint,B.length_count]

theorem represented (v : B.Rim) : ∃ i : B.Position, B.log.frame i = B.endpoint v := by
  rcases v with ⟨g,l⟩|⟨g,l⟩|u
  · obtain ⟨i,group,step⟩ := B.reg.exists_slot (Nat.zero_lt_succ 0) (B.positive l)
    exact ⟨.inl i,by rw [Sheet.frame,Draft.input,group,step]; rfl⟩
  · obtain ⟨i,group,step⟩ := B.log.tallest (B.positive l)
    exact ⟨.inr (.inl i),B.final_link i l group step⟩
  obtain ⟨i,eq⟩ := B.log.spent_iff.mp u.property
  exact ⟨.inr (.inr i),by rw [Sheet.frame,eq]; rfl⟩


end Bag
end GMP.Panels.FrozenChart

