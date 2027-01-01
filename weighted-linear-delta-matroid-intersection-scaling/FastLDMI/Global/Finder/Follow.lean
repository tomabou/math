import FastLDMI.Global.Finder.Markers

/-! # Untouched branches as successive unions are materialized -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

def Held (D : Finset V) (s : Event V K) (g : Replay.Action V K)
    (q r : V → ℤ) (L N : Matrix V V K) :=
  ¬(D ∩ s.scope).Nonempty → (g.hub = s.hub ∧ g.row = s.row) ∧
    ∀ i ∈ s.scope, N i = L i ∧ r i = q i

variable {a : V → Twig V K}

theorem held_inside (w : Held D (emit Z h l f x) act
    (opening Z h x a).q Y.q (Unroll.restore Z h M O) N)
    (p : ∀ i, Z.m i = h → i ∉ D) :
    SameFan (fun i => Z.m i = h) h act.hub f act.row x.q Y.q O N := by
  obtain ⟨⟨t,v⟩,b⟩ := w (by
    rintro ⟨i,z⟩
    obtain ⟨v,q⟩ := mem_inter.mp z
    exact p _ (mem_filter.mp q).2 v)
  have m (i : V) (r : Z.m i = h) := b i (mem_filter.mpr ⟨mem_univ _,r⟩)
  refine ⟨⟨fun i r => (m i r).2.trans (if_pos r),fun i j r z =>
    (congrFun (m i r).1 j).trans (if_pos ⟨r,z⟩)⟩,t,fun i r => ?_⟩
  rw [v]
  exact if_pos r

theorem joined (st : Stable P D) (st' : Stable Q D) (sw : Switch P Q D)
    (u : Match P Q D B Y L N)
    (m : Markers P Q D B Y L N) (t : Step P D B L s Z M)
    (a : Clip.Correct P D s act M N Y.q) (c : Seen Q B N A (fun i => i ∈ s.scope))
    (w : Held D s act B.q Y.q L N) :
    Stamp P Q (fun i => i ∈ s.scope) D Z.q (install s act Y A).q M (fan act.hub act.row * N)
      (Retains D (fun i => i ∈ s.scope) s.hub act.hub (Z.nodes s.hub)
        (.fork s.len act.row (snapshot Y A).toBed Y.nodes)) := by
  have r := a.renewal (A:=A)
  have e : (fun i => i ∈ s.scope) = (fun i => Z.m i = s.hub) :=
    funext fun i => propext (t.scope _)
  rw [e] at r c ⊢
  cases t with
  | @branch Z M h l f b O d o =>
    have layer : Replay.Layer (opening Z h b d) (Unroll.restore Z h M O) (fun i => Z.m i = h) b O :=
      ⟨fun _ v => o.inside v,fun _ _ => Opens.read_low ..⟩
    have p := layer.overlay u c
    have v := p.stamp sw o.branch.low (layer.copies u A)
    have mc := stamp p sw o.branch.low (layer.copies u A) (children (a:=d) m layer
      (fun i z => ⟨if_pos z,if_pos (o.branch.low.internal z)⟩) A)
    rw [show (emit Z h l f b).hub = h from rfl,o.tag]
    exact twin sw o.branch r mc st st' p.same (held_inside w)
      (r.stamp sw o.branch v p.same)

end Quiet

end
end FastLDMI.Global.Finder
