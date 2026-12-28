import GMP.Panels.VectorPolarity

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


def major (_h : FrozenChart G s t k a) : Node n m → Prop
  | .inl _ | .inr (.inl _) => True
  | .inr (.inr _) => False

theorem primary (v : Node n m)
    (r : (config G.matrix s).real v = true) : h.major v := by
  rcases v with _|z|_ <;> trivial

theorem glyph_major (e : t.known x = true ∨ h.major x) (nz : Physical.Uses (h.code x) y) :
    h.major y := by
  cases kx : t.known x with
  | true => exact h.primary _ (h.physical.origin _ kx _ nz)
  | false =>
    rw [h.physical.unknown _ kx,Physical.uses_unit] at nz
    exact nz ▸ e.resolve_left (by simp [kx])

def zoneOf : h.Group → Node n m → Prop
  | .inl J,x => x ∈ h.members J.val
  | .inr p,x => x = .inl (p.val,true)

theorem encoding_scope (valid : h.copy g j q) (nz : h.encoding g q b x ≠ 0) :
    h.zoneOf g x := by
  rcases g with J|p
  · cases q with
    | none => cases b <;> exact (nz rfl).elim
    | some y =>
      cases b
      · exact ((h.basis_ok.share y x nz).scanned (show h.scanned J j y from valid)).1
      exact (mem_inter.mp (h.projection (Q := h.active J.val y) nz).2.1).1
  · have eq : (inl (p.val,true) : Node n m) = x := by
      cases b <;> simp [encoding,standard,directVector,atom] at nz <;> exact nz
    exact eq.symm

theorem signal_now (nz : h.ordinarySignal c₁ x ≠ 0) :
    ∃ p, c₁ = some p ∧ ¬h.future p = true ∧
      Layout.argument h.ports.bud h.ports.src (h.projectPlug p) x ≠ 0 := by
  rcases c₁ with _|p
  · exact (nz rfl).elim
  refine ⟨p,rfl,?_⟩
  rw [ordinarySignal] at nz
  split at nz
  · exact (nz rfl).elim
  next e =>
    refine ⟨e,?_⟩
    simp only [Layout.Ports.vector] at nz
    split at nz
    · exact nz
    contradiction

end GMP.Panels.FrozenChart
