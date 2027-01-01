import FastLDMI.Replay.Action

/-! # Correctness of a single instruction in the forward pass -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Replay
open Polar Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {s : Event V K}
  {L M N A : Matrix V V K} {x y z : Stripe V K} {i j : V} {g : Action V K}

theorem avoids (t : Step P D x L s z M) (v : i ∉ s.scope) :
    group z i = group x i ∧ Agrees (group x i) x.q z.q L M := by
  rw [t.scope] at v
  cases t with
  | branch o =>
    rw [o.outside v]
    exact ⟨rfl,(Opens.retained _ _ _ _ _ v).reverse⟩

theorem joined (sw : Switch P Q D) (u : Match P Q D x y L N) (t : Step P D x L s z M)
    (a : Correct P D s g M N y.q) (c : Seen Q x N A (fun i => i ∈ s.scope)) :
    Stamp P Q (fun i => i ∈ s.scope) D z.q (install s g y A).q M (fan g.hub g.row * N)
      (Real Q (fun i => i ∈ s.scope) g.hub (install s g y A).q (fan g.hub g.row * N)
        (.fork s.len g.row (snapshot y A).toBed y.nodes)) := by
  have r := a.renewal (A:=A)
  have e : (fun i => i ∈ s.scope) = (fun i => z.m i = s.hub) :=
    funext fun i => propext (t.scope _)
  rw [e] at r c ⊢
  cases t with
  | @branch z M h l f b O d o =>
    have layer : Layer (opening z h b d) (restore z h M O) (fun i => z.m i = h) b O :=
      ⟨fun _ v => o.inside v,fun _ _ => Opens.read_low ..⟩
    have p := layer.overlay u c
    have v := p.stamp sw o.branch.low (layer.copies u A)
    exact r.stamp sw o.branch v p.same

theorem extend (sw : Switch P Q D) (u : Match P Q D x y L N) (t : Step P D x L s z M)
    (a : Correct P D s g M N y.q) (c : Seen Q x N A (fun i => i ∈ s.scope)) :
    Match P Q D z (install s g y A) M (fan g.hub g.row * N) := by
  refine ⟨u.changed t a A,u.equivalent t a A,u.block_after t a,?_⟩
  intro i
  by_cases v : i ∈ s.scope
  · have w := joined sw u t a c
    have e : group z i = (fun j => j ∈ s.scope) := by
      ext j; rw [group,(t.scope i).mp v,t.scope]
    rw [e,show (install s g y A).m i = g.hub from if_pos v,
      show (install s g y A).nodes g.hub = _ from if_pos (rfl : g.hub = g.hub)]
    exact w
  have o := Match.outer t a A v
  obtain ⟨b,d⟩ := avoids t v
  rw [b,u.kept t a A v,show (install s g y A).m i = y.m i from if_neg v]
  exact ((u.stamp i).congr d o).map fun w => w.congr rfl o

end
end FastLDMI.Replay
