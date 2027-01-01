import FastLDMI.RidgeTag.Branch
import FastLDMI.Clip.Extend
import FastLDMI.Ground.Turn

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.RidgeTag
open Polar Bundle Arbor Unroll
noncomputable section
variable {V K U W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V} {d : W → V}
  {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ : Twig V K} {i j : V}
  {X : Prop}

open Replay
variable {B Z Y : Stripe V K} {s : Event V K} {act : Action V K}


def Markers (P Q : Input V K) (D : Finset V) (B Y : Stripe V K) (L N : Matrix V V K) :=
  ∀ i, Stamp P Q (group B i) D B.q Y.q L N
    (Small.Marked Q D (group B i) (Y.m i) Y.q N (Y.nodes (Y.m i)))

theorem start (u : Ground.Leaves P Q D B L) :
    Markers P Q D B (Ground.bottom P Q D B L) L (Ground.turn D L) := by
  intro i
  apply (u.start.stamp i).map
  intro _
  simp only [Ground.bottom,Ground.low]
  split
  · exact .point
  exact .pair

theorem children (u : Markers P Q D B Y L N) (v : Replay.Layer B L C x M)
    (A : Matrix V V K) : CopiesOf P Q C D x (snapshot Y A) M N := by
  intro i w
  have h := u i
  rw [v.fiber _ w] at h
  exact h.left (v.old i w).reverse

theorem joined (pr : Prior P D) (sw : Switch P Q D) (u : Match P Q D B Y L N)
    (m : Markers P Q D B Y L N) (t : Step P D B L s Z M)
    (a : Clip.Correct P D s act M N Y.q) (c : Seen Q B N A (fun i => i ∈ s.scope)) :
    Stamp P Q (fun i => i ∈ s.scope) D Z.q (install s act Y A).q M (fan act.hub act.row * N)
      (Small.Marked Q D (fun i => i ∈ s.scope) act.hub (install s act Y A).q
        (fan act.hub act.row * N) (.fork s.len act.row (snapshot Y A).toBed Y.nodes)) := by
  have r := a.renewal (A:=A)
  have e : (fun i => i ∈ s.scope) = (fun i => Z.m i = s.hub) :=
    funext fun i => propext (t.scope _)
  rw [e] at r c ⊢
  cases t with
  | @branch Z M h l f b O d o =>
    have layer : Replay.Layer (opening Z h b d) (restore Z h M O) (fun i => Z.m i = h) b O :=
      ⟨fun _ v => o.inside v,fun _ _ => Opens.read_low ..⟩
    have p := layer.overlay u c
    have v := p.stamp sw o.branch.low (layer.copies u A)
    have mc := stamp p sw o.branch.low (layer.copies u A) (children m layer A)
    exact branch sw o.branch r mc pr (r.stamp sw o.branch v p.same)

theorem extend (pr : Prior P D) (sw : Switch P Q D) (u : Match P Q D B Y L N)
    (m : Markers P Q D B Y L N) (t : Step P D B L s Z M)
    (a : Clip.Correct P D s act M N Y.q) (c : Seen Q B N A (fun i => i ∈ s.scope)) :
    Markers P Q D Z (install s act Y A) M (fan act.hub act.row * N) := by
  intro i
  by_cases v : i ∈ s.scope
  · have w := joined pr sw u m t a c
    have e : group Z i = (fun j => j ∈ s.scope) := by
      ext j; rw [group,(t.scope i).mp v,t.scope]
    rw [e,show (install s act Y A).m i = act.hub from if_pos v,
      show (install s act Y A).nodes act.hub = _ from if_pos (rfl : act.hub = act.hub)]
    exact w
  have o := Clip.outer t a A v
  obtain ⟨b,d⟩ := avoids t v
  rw [b,Clip.kept u t a A v,show (install s act Y A).m i = Y.m i from if_neg v]
  exact ((m i).congr d o).map fun w => move w o


end
end FastLDMI.RidgeTag
