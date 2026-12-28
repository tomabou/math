import GMP.Panels.Schedule.Access
import GMP.Panels.Schedule.System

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

/-- A full pass, including setup of commitments, direct mask updates
and the final projection from the exact terminal ledger. -/
theorem ordinary (service : N.Full)
    (small : k ≤ n+1) (hs : Lower G.matrix s (2*k+1)) (w : S)
    (valid : N.base.valid (h.atStart ε) w) (cap : ℕ)
    (cover : cap ≤ Capped.cap n k) :
    N.ValidOutput cap w (Kernel.run (ordinaryTrial D N.entry) (h.scanInput ε cap w)) :=
  N.correct _ (fun P =>
    ⟨⟨N.system P⟩,(N.system P).ordinary (N.full_access P service)⟩) small hs w valid cap cover

/-- The same routine, with the charged auxiliary descent. -/
theorem short {H : Short.Tools S} (service : N.Brief H)
    (small : k ≤ n+1) (hs : Lower G.matrix s (2*k+1)) (w : S)
    (valid : N.base.valid (h.atStart ε) w) (cap : ℕ)
    (cover : cap ≤ Capped.cap n k) :
    N.ValidOutput cap w (Kernel.run (shortTrial D N.entry H) (h.scanInput ε cap w)) :=
  N.correct _ (fun P =>
    ⟨⟨N.system P⟩,(N.system P).short (N.brief_access P service)⟩) small hs w valid cap cover

end Numeric
end GMP.Panels.FrozenChart

