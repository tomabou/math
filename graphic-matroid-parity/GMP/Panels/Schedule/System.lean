import GMP.Panels.Schedule.Shift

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

attribute [local irreducible] charts pack

open Commit Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)

noncomputable def system : (N.driver P).System where
  phase := N.phase P
  roots := by
    intro x good i j core
    exact ⟨(h.central_left core).2.2.1,.root (.inl core)⟩
  rate _ good := N.rate _ _ good.valid
  shift := by
    intro x ok j b setup free p root z r paired
    obtain ⟨L,bits,rfl,rfl,file,fit⟩ := setup
    exact N.shift P x ok file fit (Nat.lt_of_sub_pos free) p root z r paired
  inherited := N.inherited

end Numeric
end GMP.Panels.FrozenChart

