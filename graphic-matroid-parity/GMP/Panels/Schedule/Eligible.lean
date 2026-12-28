import GMP.Panels.Schedule.AgendaLost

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

namespace Bag

variable {h} (B : h.Bag)


variable {ε : Bool}

/-- What is left after physical withdrawal of the selected positions
and their closed shells, before updating permissions. -/
def retained (ε : Bool) (r : Row n m) : Prop :=
  match h.unpack r with
  | none => False
  | some (.inl z) => z.val ∈ B.free
  | some (.inr d) => B.count d.group < d.step ∧ d.group ∉ B.closed ε

theorem retained_root {z : ↥h.roots} (read : h.unpack r = some (.inl z)) :
    B.retained ε r ↔ z.val ∈ B.free := by
  rw [retained,read]

theorem retained_at (read : h.unpack r = some (.inr d)) :
    B.retained ε r ↔ B.count d.group < d.step ∧ d.group ∉ B.closed ε := by
  rw [retained,read]

theorem sense_iff : B.sense ε r ↔ B.retained ε r ∧
    ∀ J j x, ∀ l : h.present (.inl J) j, ∀ sc : h.scanned J j x,
      h.unpack r = some (.inr ⟨.inl J,j,some x,l,sc⟩) → B.permits J x := by
  constructor
  · intro on
    refine ⟨?_,fun J j x l sc read => (B.at_exit.mp ((B.at_draft read).mp on)).2.2⟩
    rw [sense] at on
    rw [retained]
    rcases read : h.unpack r with _|z|d <;> rw [read] at on
    · exact on
    · exact on
    refine ⟨on.1,fun bad => ?_⟩
    obtain ⟨J,e,cl⟩ := B.closed_iff.mp bad
    exact (on.2 J e).1 cl
  rintro ⟨left,permitted⟩
  rcases read : h.unpack r with _|z|⟨J|p,j,_|x,l,sc⟩
  · rw [retained,read] at left
    exact left.elim
  · exact (B.at_root read).mpr ((B.retained_root read).mp left)
  · have yes := (B.retained_at read).mp left
    exact (B.at_draft read).mpr (B.at_zero.mpr ⟨yes.1,fun c => yes.2 (B.peak_closed.mpr c)⟩)
  · have yes := (B.retained_at read).mp left
    exact (B.at_draft read).mpr (B.at_exit.mpr ⟨yes.1,fun c => yes.2 (B.peak_closed.mpr c),
      permitted _ _ _ l sc read⟩)
  · exact (B.at_draft read).mpr (B.at_direct.mpr ((B.retained_at read).mp left).1)
  exact sc.elim

end Bag

end GMP.Panels.FrozenChart
