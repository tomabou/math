import FastLDMI.Window.Patch.Node

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

theorem Copy.tip (a : Copy C p p') (e : packet p' = packet p) (v : Tier.Tip P Y C h q M θ p) :
    Tier.Tip P Y C h q M θ p' := by
  cases v with
  | closed r => exact .closed ⟨a.stored r.1,a.guard r.2⟩
  | @expired f y L c t b d k u =>
    have w : p' = .fork 0 f y.toBed y.nodes := by
      cases p' with
      | point | pair => simp [packet] at e
      | fork l g r a =>
        simp only [packet,if_pos rfl] at e
        split at e
        · obtain ⟨rfl,rfl⟩ := e
          subst l
          rfl
        contradiction
    rw [w]
    exact .expired c t b d k u

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem pending : Tier.Pending P Y (compose P.mate x D u) (stageMap x D L) (θ-u) := by
  have y := z₀.pending
  refine ⟨y.fixed,fun h e => (copy z₀ e).tip ?_ (y.parts _ e),y.localMap,y.alt,
    y.border,y.price⟩
  have q := packet_eq z₀ h
  change packet (node _ _ _ _ (rename x D h)) =
    packet (Arbor.replace _ _ _ _ (rename x D h)) at q
  change rename x D h = h at e
  rw [e] at q
  exact q

theorem equal_undo :
    undo (compose P.mate x D u) = undo (stage P.mate x D u) := by
  unfold undo
  simp only [packet_eq z₀]
  rfl

theorem same_m :
    (move P.mate x D u).m = (advance P.mate x D u).m := by
  funext i
  change scatter _ _ = scatter _ _
  rw [scatter,scatter,packet_eq z₀]
  rfl

theorem same_B : (move P.mate x D u).B = (advance P.mate x D u).B := by
  ext i j
  change reload _ _ _ = reload _ _ _
  rw [reload,reload,of_apply,of_apply,packet_eq z₀,equal_undo z₀]
  rfl

theorem advance_ok :
    Tier.Cache P Y All (move P.mate x D u) (moved P.mate x L D u) ∧
    Tier.Clear Y All (move P.mate x D u) (θ-u) := by
  have e : Tier.internal (compose P.mate x D u) = Tier.internal (stage P.mate x D u) := by
    ext i j
    rw [Tier.internal,Tier.internal,of_apply,of_apply,packet_eq z₀]
    rfl
  have a := (pending z₀).finish
  rw [Tier.recovered,equal_undo z₀,e] at a
  exact a

theorem same_joint (i j : V) :
    Stability.joint (move P.mate x D u) i j = Stability.joint (advance P.mate x D u) i j := by
  rw [Stability.joint,Stability.joint,same_m z₀]
  have e : ∀ h, scatter (stage P.mate x D u) h = h → Stability.depth i j (recover (compose P.mate x D u) h) =
      Stability.depth i j (recover (stage P.mate x D u) h) := by
    intro h p
    rw [recover,recover,packet_eq z₀]
    cases v : below (stage P.mate x D u) h with
    | none =>
      change Stability.depth _ _ (node _ _ _ _ _) = Stability.depth _ _ (Arbor.replace _ _ _ _ _)
      rw [scatter,v] at p
      exact (copy z₀ p).depth i j
    | some v => rfl
  exact if_congr Iff.rfl (e _ (z₀.pending.fixed_out i)) rfl

end Patch

end
end FastLDMI.Gliding
