import Rank2.Internal.CordNoGrowth

/-! The reselected graph stays prime throughout two moves. Each
vanishing representative table then has the old defect support. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

open Rank2.Prime (Standard)
variable {Y Z : Cells m K}

theorem Frame.chosen (h : Frame W f σ) (k l : Fin m) :
    Bag.Rep (Edge W) f (choose W f σ k l) := by
  have h₁ := (graph_of_replacement h.part h.graph h.rep (prefer_live _ h.part k)).1
  exact (graph_of_replacement h.part h.graph h₁ (prefer_live _ h.part l)).1

structure Travel (W Z : Cells m K) (v : Fin m) : Prop where
  start : Standard (clean W)
  stop : Standard (clean Z)
  forward : Pulse.Turn (clean W) (clean Z) v
  reverse : Pulse.Turn (clean Z) (clean W) v

structure ShiftPair (W Y Z : Cells m K) (k l : Fin m) : Prop where
  left : Travel W Y l
  right : Travel Y Z k
  mid : Pulse.Includes (clean W) (clean Y)
  last : Pulse.Includes (clean W) (clean Z)

structure Kept (W Z : Cells n K) : Prop where
  origin : Rigid (clean W)
  same : Edge Z = Edge W
  back : Pulse.Includes (clean Z) (clean W)

theorem view_same (σ : Fin n → Fin m) (e : Edge (view (clean Z) σ) = Edge (view (clean W) σ)) :
    Edge (view Z σ) = Edge (view W σ) := by
  rw [←clean_view,←clean_view,Exchange.clean_edge,Exchange.clean_edge] at e
  exact e

namespace ShiftPair
variable (h : ShiftPair W Y Z k l)
    (ht : Path W τ k l) (hw : Rigid (clean (view W τ)))
include h ht hw

theorem first : Edge (view Y τ) = Edge (view W τ) :=
  view_same τ (ht.once.graph h.left.start h.left.stop hw (view_includes τ h.mid) h.left.forward)

theorem middle (hs : Silent (clean (view Y τ)) (Support.all n)) :
    Rigid (clean (view Y τ)) ∧ Pulse.Includes (clean (view Y τ)) (clean (view W τ)) := by
  obtain ⟨r,_,e⟩ := ht.once.step h.left.start h.left.stop hw hs (view_includes τ h.mid)
    h.left.forward h.left.reverse
  exact ⟨r,e⟩

theorem second (hs : Silent (clean (view Y τ)) (Support.all n)) :
    Edge (view Z τ) = Edge (view W τ) := by
  obtain ⟨r,e⟩ := h.middle ht hw hs
  have hb := ht.twice.move (show l ∈ ({l} : Set (Fin m)) from rfl) h.left.forward
  have hh := hb.graph h.right.start h.right.stop r (e.trans (view_includes τ h.last))
    h.right.forward
  exact (view_same τ hh).trans (h.first ht hw)

theorem finish (hs : Silent (clean (view Y τ)) (Support.all n))
    (hg : Silent (clean (view Z τ)) (Support.all n)) :
    Kept (view W τ) (view Z τ) := by
  obtain ⟨r,e⟩ := h.middle ht hw hs
  have hb := ht.twice.move (show l ∈ ({l} : Set (Fin m)) from rfl) h.left.forward
  have hh := hb.step h.right.start h.right.stop r hg (e.trans (view_includes τ h.last))
    h.right.forward h.right.reverse
  exact ⟨hw,h.second ht hw hs,hh.2.2.trans e⟩

end ShiftPair
end Rank2.Internal.Sack
