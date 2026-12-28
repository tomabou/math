import GMP.Panels.RimSignal
import GMP.Panels.KeyNow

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


theorem now_load (now : h.future p₁ = false) : B.load (some p₁) = h.audible (some p₁) := by
  have no : B.secret (some p₁) = 0 := by
    rcases p₁ with ⟨J|p,j,E⟩|_ <;> try rfl
    have early : j = 0 := by simpa [future,UMP.Shell.Chain.later] using now
    change B.pin J j = _
    rw [pin]
    split
    · split <;> first | omega | rfl
    rfl
  rw [load,no,add_zero]

theorem now_port (now : h.future p₁ = false)
    (tie : h.age (some p₁) + B.gauge v = 2*k+1) :
    ∑ x, B.portRow v x * B.load (some p₁) x = h.plate (some p₁) (B.endpoint v) := by
  rw [B.now_load now,← B.endpoint_signal]
  change h.age (some p₁) + h.age (B.endpoint v) = _ at tie
  obtain ⟨p,e,ne⟩ := B.endpoint_now v
  rw [e] at tie ⊢
  exact (h.now_plate now ne tie).symm

theorem row_anchor (J : h.Peak) (busy : 0 < B.count (.inl J))
    (l : 0 < h.lengths B.proposal (.inl J)) (v : B.Rim) :
    B.portRow v (B.anchor J busy) = if v = .inr (.inl ⟨.inl J,l⟩) then 1 else 0 := by
  split
  · next eq =>
    subst v
    exact B.anchor_visible busy
  next diff =>
    by_contra nz
    exact diff (h.scope_unique (h.row_support nz) (B.anchor_mem busy))


end Bag
end GMP.Panels.FrozenChart

