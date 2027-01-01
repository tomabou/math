import FastLDMI.Global.Finder.Twin

/-! # Pairing the two replay stripes group by group -/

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

def Markers (P Q : Input V K) (D : Finset V) (B Y : Stripe V K) (L N : Matrix V V K) :=
  ∀ i, Stamp P Q (group B i) D B.q Y.q L N
    (Retains D (group B i) (B.m i) (Y.m i) (B.nodes (B.m i)) (Y.nodes (Y.m i)))

theorem start (u : Ground.Leaves P Q D B L) :
    Markers P Q D B (Ground.bottom P Q D B L) L (Ground.turn D L) := by
  intro i
  apply (u.start.stamp i).map
  intro _
  simp only [Ground.bottom,Ground.low]
  have b := u.valid.real i
  generalize h : B.nodes (B.m i) = z at b ⊢
  cases b with
  | point p => rw [if_pos p.fixed]; exact .point
  | pair p =>
    rw [if_neg (Ne.symm p.ne)]
    apply Retains.pair
    intro q j k a b
    rw [Ground.turn,of_apply,if_neg (q _ a)]
    exact p.read _ _ a b
  | fork _ _ => exact False.elim (u.finished _ _ _ _ _ h)

variable {a : V → Twig V K}

theorem children (u : Markers P Q D B Y L N) (v : Replay.Layer B L C x M)
    (r : ∀ i, C i → B.m i = x.m i ∧ B.nodes (x.m i) = a (x.m i))
    (A : Matrix V V K) : Access P Q C D x a (snapshot Y A) M N := by
  intro i w
  have h := u i
  rw [v.fiber _ w,(r i w).1,(r i w).2] at h
  exact h.left (v.old i w).reverse

theorem outside (t : Step P D B L s Z M) (v : i ∉ s.scope) :
    Z.m i = B.m i ∧ Z.nodes (Z.m i) = B.nodes (B.m i) := by
  rw [t.scope] at v
  cases t with
  | branch o => simp only [emit] at v; simp [opening,v,o.valid.fixed]

end Quiet

end
end FastLDMI.Global.Finder
