import GMP.Panels.VectorSide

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


variable (run : Change.Lineage G.matrix s t h.code)

include run

theorem following_side (nz : B.following J j x ≠ 0) (C : SignalSpace n m) :
    (config G.matrix s).base x ≠ h.polarity (.some (.inl (.inl J,j,C))) := by
  unfold following at nz
  split at nz
  · next busy =>
    split at nz
    · next e =>
      rw [e.1,← h.path_side run nz]
      exact h.hit_polarity (B.scanned_anchor busy) busy C
    contradiction
  contradiction

theorem offset_side (nz : B.offset c₁ x ≠ 0) :
    (config G.matrix s).base x ≠ h.polarity c₁ := by
  rcases c₁ with _ | ⟨J|p,j,C⟩ | ⟨J|p,j,C⟩ | z
  · exact (nz rfl).elim
  · exact B.following_side run nz C
  · exact (nz rfl).elim
  · simp only [offset] at nz
    split at nz
    · exact h.signal_side nz
    contradiction
  · exact (nz rfl).elim
  exact (nz rfl).elim

theorem vector_side {x : ↥B.U} (nz : B.vector c₁ x ≠ 0) :
    (config G.matrix s).base x.val ≠ h.polarity c₁ := by
  by_cases hit : B.offset c₁ x.val = 0
  · rw [vector,hit,add_zero] at nz
    exact h.signal_side nz
  exact B.offset_side run hit


end Bag
end GMP.Panels.FrozenChart

