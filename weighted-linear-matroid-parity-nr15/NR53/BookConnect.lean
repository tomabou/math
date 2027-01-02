import NR53.BookArrive

/-! Select one ordinary-pair operation or descend to an actual page. Parent and child share the same axis labels and each positive descent is to a proper subtree. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
variable {w : Directory F J} {i : J}
open Pins
variable {V : Type} [Fintype V] [DecidableEq V]

def pass (a : Argument F) (p : ℕ) (z : Mem F) : Argument F := (child a p,z)

def Connected (w : Directory F J) (i : J) (c : Channels F IDs V (size (w.arg i)))
    (tip : V → Fin (size (w.arg i))) :=
  ∀ k z, test c k z →
    let a := pass (w.arg i) (c.pin k).val z
    match w.ref i (tip k).val with
    | none => branch a = false ∧ returned c k z (Labels.terminal a)
    | some y => ∃ j, w.raw j = a ∧ w.zone j = (w.zone i).atNode y ∧
        ∀ u, w.claim j u → returned c k z u

structure Node (w : Directory F J) (i : J) where
  V : Type
  [v : Fintype V]
  [d : DecidableEq V]
  c : Channels F IDs V (size (w.arg i))
  tip : V → Fin (size (w.arg i))
  job : Pins.Job (slate (w.arg i)) c tip (heavy (w.arg i)).data
    (count (w.arg i)) (pivot (w.arg i)) (w.claim i)
  links : Connected w i c tip

attribute [instance] Node.v Node.d

namespace Node
variable (n : Node w i)

theorem asks (e : 0 < δ) (k : n.V) (z : Mem F) :
    (w.stem e).ask i (n.tip k).val z = pass (w.arg i) (n.c.pin k).val z := by
  refine Prod.ext ?_ rfl
  change (data (w.arg i) (heavy (w.arg i)).run).2.2.1 ((slate (w.arg i)).owner (n.tip k).val) = _
  rw [n.job.owner]
  exact child_at (a:=w.arg i) (r:=(heavy (w.arg i)).run) (n.c.pin k).isLt

def descent (n : Node w i) (e : 0 < δ) (h : w.Legal) : Stem.Descent (w.stem e) δ w.goal i where
  V := n.V
  c := n.c
  tip := n.tip
  job := n.job
  step := by
    intro k z u
    have l := n.links k z u
    have q := n.asks e k z
    let a := pass (w.arg i) (n.c.pin k).val z
    dsimp only at l
    cases m : w.ref i (n.tip k).val with
    | none =>
      rw [m] at l
      refine ⟨.inr ⟨a,l.1⟩,q.symm,gate_pos _ _ _,?_,?_⟩
      · change 1 ≤ fee (w.zone i) δ (w.ref i (n.tip k).val)
        rw [m,fee_tip]
      intro y p
      have t : y = Labels.terminal a := p
      exact t.symm ▸ l.2
    | some y =>
      rw [m] at l
      obtain ⟨j,d,r,g⟩ := l
      refine ⟨.inl j,d.trans q.symm,?_,?_,g⟩
      · change (w.zone j).level < (w.zone i).mid
        rw [r]
        exact (w.zone i).descend ((h.share i).parent _ _ m)
      change (w.zone j).time δ ≤ fee (w.zone i) δ (w.ref i (n.tip k).val)
      rw [r,m]
      exact fee_cover _ _
end Node

end Book
end NR53.Recovery
