import FastLDMI.Tier.Clip.Extract

/-! # Normalization of the children of newly written and inherited packets -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


open Batch Pulse
variable [DecidableEq K] {G : Deck V K}

theorem Clipped.fold (r : Axis V) (a : h ∈ G.roots) (p : G.nodes h = .fork l f B c)
    (g : Clipped m (G.bins h) (G.part h) h (G.nodes h)) :
    ∃ v, (gather r G).val h = some v ∧ Normal m v.under (G.part h) v.disk.low := by
  rw [start_fork r a p,visit,bind_val,test_val]
  rw [p] at g
  split
  · rename_i b₀
    cases g with
    | fork e => exact (e ((detect_correct ..).mp b₀)).elim
    | held _ w z =>
      rw [reuse_val w]
      exact ⟨_,rfl,z⟩
  rename_i u₀
  cases g with
  | fork _ _ t => exact ⟨_,rfl,t⟩
  | held p => exact (u₀ ((detect_correct ..).mpr p)).elim

theorem Clipped.hold (r : Axis V) (a : h ∈ G.roots) (p : G.nodes h = .fork l f B c)
    (u : G.part h (G.next h)) (g : Clipped m (G.bins h) (G.part h) h (G.nodes h)) :
    Clipped m (Inventory.renew r G).val.1 (G.part h) (G.next h)
      ((Inventory.renew r G).val.2 (G.next h)) := by
  obtain ⟨v,e,w⟩ := g.fold r a p
  have k := Inventory.active (x:=G) r a
  have h₂ : (Inventory.renew r G).val.2 = (rollup r G).val.2 := by rw [renew_val]
  rw [h₂,rollup_val,putPackets_node r u e]
  rw [rollup_val] at k
  refine .held (k.pinned.mpr (fun _ t => putPackets_owner r t e))
    ((k.read u).trans (putPackets_read r u e)) ?_
  intro i l
  rw [k.under u,putPackets_under r u e]
  exact w i l

end
end FastLDMI.Tier
