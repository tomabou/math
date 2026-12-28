import GMP.Panels.BagKeep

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

def Mouth (J : h.Peak) (r : Row n m) :=
  ∃ d, h.unpack r = some (.inr d) ∧ d.group = .inl J

def High (J : h.Peak) (i : ℕ) (r : Row n m) :=
  h.Mouth J r ∧ h.rank r = i+1 ∧ ¬ Scene.descends h r

def Low (J : h.Peak) (i : ℕ) (r : Row n m) :=
  h.Mouth J r ∧ h.rank r = i+1 ∧ Scene.descends h r

namespace Bag

variable {h} (B : h.Bag) {ε : Bool}

def forced (x y : Row n m) := ∃ J i, B.height J < i ∧ h.High J i x ∧ h.Low J i y

noncomputable def view (ε : Bool) : h.Scene :=
  ⟨B.table,B.reduced,B.sense ε,fun _ => B.known,B.forced⟩

theorem aligned_view (ε : Bool) : (B.view ε).Aligned := fun _ _ t => B.aligned t

theorem permission (ε : Bool) : (B.view ε).Permission := by
  constructor
  · intro J j b ok x sc live
    obtain ⟨bound,openNow,_⟩ :=
      B.at_exit.mp ((B.at_slot (ε := ε) ok (q := some x) sc).mp live)
    exact (B.at_slot ok (q := none) trivial).mpr (B.at_zero.mpr ⟨bound,openNow⟩)
  · intro J j b ok x y sc live near
    obtain ⟨bound,openNow,permit⟩ :=
      B.at_exit.mp ((B.at_slot (ε := ε) ok (q := some x) sc).mp live)
    exact (B.at_slot ok (q := some y) (near.scanned sc)).mpr
      (B.at_exit.mpr ⟨bound,openNow,fun used => near.allowed (permit used)⟩)
  intro J j b ok x y sc sy live nz
  obtain ⟨bound,openNow,permit⟩ :=
    B.at_exit.mp ((B.at_slot (ε := ε) ok (q := some x) sc).mp live)
  exact (B.at_slot ok (q := some y) sy).mpr
    (B.at_exit.mpr ⟨bound,openNow,B.permits_support permit sc nz⟩)

theorem supported (ε : Bool) : (B.view ε).Supported := (B.permission ε).supported

noncomputable def copies (ε : Bool) :
    Board.Copies (B.view ε).virtual (B.view ε).physical h.namesAt.unit :=
  (B.view ε).copies (B.supported ε)

theorem old {q : h.Batch} (ok : q.Regular B.table) (new : (B.insertDay ok).forced r w) :
    B.forced r w := by
  obtain ⟨J,i,t,a,b⟩ := new
  exact ⟨J,i,(B.height_mono ok J).trans_lt t,a,b⟩

theorem authorized_day {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z) :
    B.authorized ε Y.sheet :=
  fun i => (B.at_draft (Y.pick_read i)).mp (Y.pick_live i)

end Bag
end GMP.Panels.FrozenChart

