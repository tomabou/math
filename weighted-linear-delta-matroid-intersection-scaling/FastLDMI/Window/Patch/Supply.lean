import FastLDMI.Window.Patch.Coverage

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

theorem shorten (v : Deep Y order d E h p X) (u : ℤ) :
    Deep Y order d E h (shorter u p) X := by
  cases v with
  | zero => exact .zero
  | fork a b c y => exact .fork a b c y
  | closed g =>
    apply Deep.closed
    cases p with
    | point | pair => intro _ _ _ _ e; contradiction
    | fork l f b a =>
      intro _ _ _ _ _
      exact g l f b a rfl

structure Supply (Y : Tier.Bin V K) (R : V → Prop) (x : Store V K) (D : Decision V K)
    (order : List V) (d : ℕ) (X : Matrix V V K) : Prop where
  high : x.B = remainder x.m X
  idle : ∀ i, ¬ R i → D.mode i = .off
  ready : ∀ i, R i → D.mode i ≠ .full →
    Deep Y order (d+1) (cut x.m i) (x.m i) (x.nodes (x.m i)) X

variable (z₀ : Tier.Move P Y x L D u θ)
    (a₀ : Supply Y R x D order d X)
include z₀ a₀

theorem covered : Coverage Y (compose P.mate x D u) order d (raw P.mate x D u X) := by
  intro i o f t
  have e := (opening z₀ t).1
  exact open_ok z₀ t (a₀.ready i (by
    by_contra q; have := a₀.idle _ q; rw [e] at this;contradiction) (by rw [e];decide))

theorem masked :
    (move P.mate x D u).B = remainder (move P.mate x D u).m (raw P.mate x D u X) :=
  Coverage.mask (pending z₀) (covered z₀ a₀) (exterior z₀ a₀.high)

theorem advance_deep (v : R i) (q : D.mode i ≠ .full) :
    let e := move P.mate x D u
    Deep Y order d (cut e.m i) (e.m i) (e.nodes (e.m i)) (raw P.mate x D u X) := by
  let y := compose P.mate x D u
  cases a : Arbor.below y i with
  | some t =>
    obtain ⟨o,f⟩ := t
    exact Coverage.child (pending z₀) (covered z₀ a₀) a
  | none =>
    obtain ⟨k,m,g⟩ := live (pending z₀) a
    obtain ⟨w,s⟩ := preserves z₀ q
    have c : cut (move P.mate x D u).m i = cut x.m i := by
      ext j; rw [mem_cut,mem_cut]
      exact iff_of_eq (congrFun (m.trans s) _)
    have f := bare z₀ q X
    have p := asleep a (D.transformed X)
    rw [show clan y.m i = _ from s] at p
    have t : Tier.Trial.EqualOn (· ∈ cut x.m i) X (raw P.mate x D u X) :=
      fun i j a b => (f i j (mem_cut.mp a) (mem_cut.mp b)).trans (p _ _ (mem_cut.mp a) (mem_cut.mp b))
    have r := ((a₀.ready i v q).lower (Nat.le_succ d)).same t
    change Deep _ _ _ (cut (move P.mate x D u).m i) ((release y).m i)
      ((release y).nodes ((release y).m i)) _
    rw [c,g,k]
    change Deep _ _ _ _ (rename x D i) (node _ _ _ _ (rename x D i)) _
    change rename x D i = x.m i at w
    cases h : D.mode i with
    | off => simp only [node,ends z₀,h]; rw [w]; exact r
    | pin => simp only [node,ends z₀,h]; rw [w]; exact shorten r _
    | full => exact (q h).elim

end Patch

end
end FastLDMI.Gliding
