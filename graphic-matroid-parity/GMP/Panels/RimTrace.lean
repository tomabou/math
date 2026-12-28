import GMP.Panels.RimEarlier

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

open scoped Classical
open Sum GMP.Search.Names GMP.Shell.Meta

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

variable {v w : B.Rim}


theorem visible_end (unused : B.Unused c₁) (i : B.Position)
    (visible : B.log.dual c₁ i ≠ 0) :
    (∃ v : B.Rim, B.log.frame i = B.endpoint v) ∨
      ∃ g j, 1 < j ∧ j ≤ B.count g ∧ B.log.frame i = h.inlet g j := by
  rcases i with i|i|i
  · have bound : (B.log.slot i).step ≤ B.count (B.log.slot i).group := B.log.height_at i
    have pos := (B.log.slot i).live.2.1
    by_cases gt : 1 < (B.log.slot i).step
    · exact .inr ⟨_,_,gt,bound,rfl⟩
    left
    have live : 0 < h.lengths B.proposal (B.log.slot i).group := by
      rw [B.length_count]
      omega
    exact ⟨.inl ⟨_,live⟩,by rw [Sheet.frame,Draft.input,show (B.log.slot i).step = 1 by omega]; rfl⟩
  · left
    have bound : (B.log.slot i).step ≤ B.count (B.log.slot i).group := B.log.height_at i
    have pos := (B.log.slot i).live.2.1
    have top := bound.eq_or_lt.resolve_right fun lt => visible (B.earlier_zero unused i lt)
    have live : 0 < h.lengths B.proposal (B.log.slot i).group := by
      rw [B.length_count]
      omega
    exact ⟨_,B.final_link i live rfl top⟩
  · exact .inl ⟨.inr (.inr ⟨_,B.log.spent_iff.mpr ⟨i,rfl⟩⟩),rfl⟩


end Bag
end GMP.Panels.FrozenChart
