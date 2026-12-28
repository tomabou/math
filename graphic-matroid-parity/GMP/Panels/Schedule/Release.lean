import GMP.Panels.Schedule.Eligible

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

open Ancestry

open GMP.Panels.Cuts

attribute [local irreducible] charts pack

namespace Calendar

variable {h} (P : h.Calendar)


variable {B B' : h.Bag} {ε : Bool} {d d' : Dates} {U : Finset ℕ}
  {L R : Links}

theorem after (old : B.InTime ε d) (new : B'.InTime ε d')
    (before : Due P.scheme d L) (now : Due P.scheme d' R)
    (size : Bound P.valid.forest L U) (on : B.sense ε r) :
    B'.sense ε r ↔ B'.retained ε r ∧ r ∉ lost P.ranks L R := by
  constructor
  · intro yes
    refine ⟨(B'.sense_iff.mp yes).1,fun removed => ?_⟩
    obtain ⟨J,j,x,l,sc,read,del⟩ := P.lost_unit removed (B.known on)
    have live := B'.at_exit.mp ((B'.at_draft read).mp yes)
    exact (mem_deleted.mp del).2.2 ((P.enabled new now live.2.1 sc.1).mpr live.2.2)
  rintro ⟨left,keep⟩
  refine B'.sense_iff.mpr ⟨left,?_⟩
  intro J j x l sc read
  have live := B.at_exit.mp ((B.at_draft read).mp on)
  have no : ¬B'.Closed ε J := by
    intro closed
    exact ((B'.retained_at read).mp left).2 (B'.peak_closed.mpr closed)
  apply (P.enabled new now no sc.1).mp
  by_contra gone
  have short : h.stamp x < L.size := by
    rw [size.size]
    exact h.stamp_lt x
  exact keep (P.lose_unit l sc read (mem_deleted.mpr
    ⟨short,(P.enabled old before live.2.1 sc.1).mpr live.2.2,gone⟩))

end Calendar

end GMP.Panels.FrozenChart

