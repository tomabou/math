import FastLDMI.Audit.CellOrigin.Isolated
import FastLDMI.Audit.CellOrigin.Sweep

/-!
# Joining both phases at the shared table

Only the returned matrix of the private sweep is fed to the history.
All new beds use that one matrix, the rendered root is a second output
table, and the non-swept argument remains the other component of the pair.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Buffer Isolated Replay Shear

theorem replay_history (v : Axis V) (T : MM.Kernels)
    (s : Fin k → Event V K) (Y : Stripe V K) (a : Fin k → Action V K)
    (r : List (Event V K)) (A : Matrix V V K) (size : 4 ≤ v.len) :
    let q := Isolated.replay v T s Y a r A
    let p := Reframe.replay v T s Y a r A
    let x := rev r []
    let l := Thaw.labels v x.val
    let c := copy v A
    Fits q p ∧ ∃ (X : Matrix V V K) (z : Stripe V K) (t u : ℕ),
      Sweep T.thin v v.len l.val c.value X t ∧
      History v X Y k z u ∧
      q.val = (base X z,A) ∧
      q.time = 2 + (c.events.length+1+
        (2+(x.time+1+(l.time+1+t))+1+ (3+u+1+((paint v X z).events.length+1+4)))) := by
  refine ⟨Isolated.replay_exact v T s Y a r A size,?_⟩
  let c := copy v A
  let X := (Thaw.restore T.thin v r c.value).val
  let z := (steps Y (Replay.Code.perform v s a X) k le_rfl).val
  obtain ⟨t,b,w⟩ := Buffer.restore_exact T.thin v r c.value
  obtain ⟨u,h,j⟩ := replay_prefix v X Y s a k le_rfl
  have e := (paint_exact v X z).1.trans (root_render v X z).2.1
  refine ⟨X,z,t,u,b,h,?_⟩
  dsimp only [z,X,c] at e j w
  simp only [Isolated.replay,privateRun,next_val,next_time,scalar_val,scalar_time,
    paid_val,paid_time,ref_val,ref_time,e,w,j,Pulse.join]
  exact ⟨rfl,rfl⟩

theorem History.direct {d : Axis V} {X : Matrix V V K} {initial x : Stripe V K}
    {n t : ℕ} (h : History d X initial n x t) (i : V) (fresh : x.nodes i ≠ initial.nodes i) :
    ∃ j s y, ∃ p : Instruction V K, j < n ∧ History d X initial j y s ∧
      x.nodes i = Twig.fork p.length (p.row d) (held X y) y.nodes ∧
      (∀ a z,
        let u := (View.request K a z).run (View.mk y.m X)
        u.1 = (Pulse.cell (held X y).B a z).val ∧ u.2 ≤ 7 ∧
        u = if y.m a = y.m z then (0,5) else (X a z,7)) := by
  obtain ⟨j,s,y,p,l,e,_,r,_⟩ := (h.origin i).resolve_left fresh
  exact ⟨j,s,y,p,l,e,r,held_read X y⟩

end
end FastLDMI.Audit.CellOrigin
