import NR53.ShellSpine
import NR53.ShellUpperCost

/-! Every valid upper edge has a cached list of exactly the indices of the selected physical trace. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}

namespace Scene
variable (s : Scene F)

open UMP.Shell.TreeTransfer.Twins
open NR53.Transfer

def paths : ℕ → Paths
  | 0 => emptyPaths
  | n+1 => writePaths s.m n (paths n) (oriented (s.sentEdges n))

def saved (n : ℕ) (x y : s.V) := readPath s.m n (s.paths n) (addr x) (addr y)

theorem links_succ (n : ℕ) : s.links (n+1) = Twins.pairs (s.sentEdges n) := rfl

variable {s} {a : s.V → ℕ}

theorem Context.links (c : s.Context a f) (n : ℕ) :
    s.links n = Adapt.links a s.h s.step n := by
  unfold Scene.links Adapt.links Adapt.page
  rw [c.center]

set_option maxHeartbeats 900000 in
theorem Context.saved (c : s.Context a f) {x y : s.V} (n : ℕ)
    (b : s.h+1+n ≤ f) (e : TreeBasis.tree (s.links n) x y) :
    s.saved n x y = Reel.image 0 Fin.val (Adapt.trace a s.h s.step n x y) := by
  induction n generalizing x y with
  | zero =>
    change add s.m (addr x) (nil 0) = Reel.image 0 Fin.val (slot x)
    simpa only [List.append_nil,image_nil] using add_eq x []
  | succ n ih =>
    have before := (Adapt.prior_spec c.valid n b ((c.links _ ▸ e) :
      TreeBasis.tree (Adapt.links a s.h s.step (n+1)) x y)).1
    rw [← c.links] at before
    have old := ih (by omega) before
    rw [s.links_succ] at e
    obtain ⟨v,m,h,k⟩ := oriented_iff.mp e
    obtain ⟨u,z⟩ : ∃ u, (oriented (s.sentEdges n)).find?
        (fun w => decide (w.i = x ∧ w.j = y)) = some u := by
      cases q : (oriented (s.sentEdges n)).find?
          (fun w => decide (w.i = x ∧ w.j = y)) with
      | none => exact (List.find?_eq_none.mp q v m (decide_eq_true ⟨h,k⟩)).elim
      | some u => exact ⟨u,rfl⟩
    have prev : Adapt.priorPair a s.h s.step n x y = (u.x,u.y) := by
      unfold Adapt.priorPair
      rw [← c.links]
      unfold sentEdges at z
      simp only [z]
    rw [prev] at old
    rw [Adapt.trace_succ,prev,List.append_assoc]
    rw [Scene.saved,readPath,ite_eq_right (Nat.succ_ne_zero _),paths]
    rw [readPaths z]
    unfold Scene.saved at old
    rw [old,add_eq,add_eq]

end Scene
end NR53.Shell
