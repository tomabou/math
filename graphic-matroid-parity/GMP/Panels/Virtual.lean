import GMP.Panels.ActualRoot
import GMP.Shell.Setup

/-!
# Reading mathematical rows from the physical metadata

The third component of a draft names its scanned unit. Missing units
are zeros for shell steps and the prescribed second endpoint for
direct pairs. Step numbers here are one based.
-/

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

abbrev Row (n m : ℕ) := Fin (numRows n m)

def topID (J : h.Peak) := num (h.bud J.val)

def depth (J : h.Peak) :=
  GMP.Shell.Layout.depth a.positions (2*k+1) (h.topID J) a.positions.size

def zeroSlot (J : h.Peak) (j : ℕ) :=
  GMP.Shell.Layout.first a.positions m (h.topID J) j

def odd (g : h.Group) :=
  GMP.Shell.Layout.odd (Frozen.atName a.positions (h.first g))

def limit : h.Group → ℕ
  | inl J => h.depth J
  | inr _ => 1

def scanned (J : h.Peak) (j : ℕ) (x : Node n m) :=
  x ∈ h.members J.val ∧ t.Listed x ∧ h.level x = h.base J.val + j

def copy : h.Group → ℕ → Option (Node n m) → Prop
  | inl J, j, some x => h.scanned J j x
  | _, _, none => True
  | inr _, _, some _ => False

def present (g : h.Group) (j : ℕ) :=
  h.odd g ∧ 0 < j ∧ j ≤ h.limit g

structure Draft (h : FrozenChart G s t k a) where
  group : h.Group
  step : ℕ
  key : Option (Node n m)
  live : h.present group step
  exit : h.copy group step key

abbrev Tile := h.roots ⊕ h.Draft

variable {q : Option (Node n m)}

theorem id_pos (J : h.Peak) : 0 < h.topID J := positive _

include h in
theorem id_bound (x : Node n m) : num x < a.positions.size := by
  rw [h.positions.size]
  exact Names.bound _

theorem id_inj (e : h.topID J = h.topID K) : J = K :=
  Subtype.ext (h.same_top (h.peak J) (h.peak K) (Names.injective e))

theorem depth_bound (J : h.Peak) :
    h.depth J ≤ (GMP.Shell.Layout.labels a.positions m (h.topID J)).length :=
  h.layout.depth_bound (h.id_pos J).ne' le_rfl

theorem zero_bound (lo : 0 < j) (hi : j ≤ h.depth J) :
    h.zeroSlot J j < numRecords n m := by
  have e := GMP.Shell.Layout.first_lt lo (hi.trans (h.depth_bound J))
  rw [h.positions.size] at e
  exact e

theorem zero_above (J : h.Peak) (j : ℕ) : a.positions.size ≤ h.zeroSlot J j :=
  Nat.le_add_right _ _

theorem zero_inj (lo : 0 < i) (hi : i ≤ h.depth J) (lo' : 0 < j) (hi' : j ≤ h.depth K)
    (eq : h.zeroSlot J i = h.zeroSlot K j) : J = K ∧ i = j := by
  obtain ⟨id,step⟩ := GMP.Shell.Layout.first_inj lo (hi.trans (h.depth_bound J))
    lo' (hi'.trans (h.depth_bound K)) eq
  exact ⟨h.id_inj id,step⟩

theorem scan_owner (e : h.scanned J j x) : h.owner x = h.topID J :=
  (h.shell_iff x (h.peak J).1 (h.peak J).2).mpr (.inl e.1)

theorem scan_step (e : h.scanned J j x) :
    GMP.Shell.Layout.step a.positions (2*k+1) (num x) = j := by
  rw [h.step_eq (h.peak J) e.1,h.active_size (h.peak J) e.1,e.2.2,Nat.add_sub_cancel_left]

theorem scan_bound (e : h.scanned J j x) : j ≤ h.depth J := by
  have d := GMP.Shell.Layout.step_le_depth (ℓ := 2*k+1) (a := a.positions)
    (h.id_bound x) ((h.positions.scanned _).mpr e.2.1)
  have eq : GMP.Shell.Layout.owner a.positions (num x) = h.topID J := h.scan_owner e
  rw [h.scan_step e,eq] at d
  exact d

end GMP.Panels.FrozenChart
