import NR15.Stairs.Time
import NR15.Blank.Depth
import NR15.Flag.ChimeLink
import NR15.Root.MdCycleContext
import NR15.Root.MdCyclePath
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

abbrev Travel (h : Pitch) (φ : Fin n ≃ Fin n) (g z : Part F n) (r t : ℕ) :=
  Passage h.N h.H h.a φ g.shape g.owner g.chart g.bits z.shape z.owner z.chart z.bits r t

structure Move (h : Pitch) (φ : Fin n ≃ Fin n) (P : Parent F I n k a)
    (g : Part F n) (Q : Parent F I n k b) (z : Part F n) (r t : ℕ) : Prop where
  order : b = pairs φ a
  coupled : Cycle.Bound φ P Q
  duration : Travel h φ g z r t

namespace Move

theorem idle : Move h (Equiv.refl _) P g P g 0 0 :=
  ⟨rfl,Cycle.Bound.refl _,Passage.idle⟩

theorem local_step (w : Travel h (Equiv.refl _) g z r t) :
    Move h (Equiv.refl _) P g P z r t := ⟨rfl,Cycle.Bound.refl _,w⟩

variable (m : Move h φ P g Q f r s)
include m

theorem trans (w : Move h ψ Q f R z u t) :
    Move h (ψ.trans φ) P g R z (max r u) (s+t) := by
  refine ⟨?_,m.coupled.trans w.coupled,m.duration.trans w.duration⟩
  rw [w.order,m.order]
  rfl

theorem more (w : r ≤ u) (w' : s ≤ t) :
    Move h φ P g Q f u t :=
  ⟨m.order,m.coupled,m.duration.more w w'⟩

theorem anchor
    (v₀ : Weave.Anchored h.N h.H x g.shape g.owner g.bits) :
    Weave.Anchored h.N h.H x f.shape f.owner f.bits := by
  intro l α q j w
  obtain ⟨l',β,g₁,u₁,y₁⟩ := m.duration.site _ _ q
  rw [(y₁ j w).2]
  exact v₀ g₁ (φ j) (by change j ∈ φ ⁻¹' β.zone; rwa [←u₁])

end Move

structure FreshCut (h : Pitch) (i : ℕ) (g : Part F n) : Prop where
  low : Low h.N h.H (h.far i + 1) g.shape g.chart g.bits (h.height i)
  high : Margin g.shape g.chart (h.height i)
  held : Weave.Anchored h.N h.H (h.near i-2) g.shape g.owner g.bits

structure Usable (h : Pitch) (c : Mem ℕ) (i : ℕ) (g : Part F n) : Prop where
  low : Low h.N h.H (h.far i + 1) g.shape g.chart g.bits (h.depth i)
  high : Margin g.shape g.chart (h.height i - h.time c i)
  held : Weave.Anchored h.N h.H (h.near i-2) g.shape g.owner g.bits

theorem FreshCut.used (v₀ : FreshCut h i g) (m : Move h φ P g Q f r t)
    (z₀ : h.Valid) (w : Fresh h.P h.d c) (q : i ≤ h.d) (j : r ≤ h.height i)
    (x : t ≤ h.time c i) : Usable h c i f := by
  have := z₀.lapse w q
  have l := h.sizes q
  exact ⟨m.duration.low v₀.low (by omega) (by unfold Pitch.depth;omega),
    m.duration.reserve v₀.high (by omega),m.anchor v₀.held⟩


end NR15.Stairs
