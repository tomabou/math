import RTinyJobTests
import RLoop

/-!
# Scalar and directed searches in the first-order language

A scan returns the address of its first successful tuple. The scalar
scan uses reversed addresses internally, and an ordinary tuple address
for its output. Invalid supports are skipped before any field gate.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe
variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]

def Reads.whenSome {X : E → Type} {x : ∀ w, X w} {R : ∀ w, Image (X w)}
    {b : E → Bool} (hx : Reads γ (fun w => R w (x w))) (hb : Bit γ b) :
    Reads γ (fun w => opt (R w) (if b w then Option.some (x w) else Option.none)) :=
  Bit.ite (R := fun w => opt (R w)) hb (Reads.some hx) Reads.none

namespace Makes
variable (moveJob : TinyMoves) {r : ∀ w, Network (I w)} {G : E → Fin 42 → Slot}
include moveJob

def tinyScalarTrial {a : ∀ w, Five (I w)} (hI : Width γ I) (hr : N γ r)
    (hg : V γ G) (ha : Index γ a) :
    Makes γ (fun w => Job.tinyScalarTrial (r w) (G w) (a w)) (fun _ => opt idx) := by
  have hp := ha.quint hI
  unfold Job.tinyScalarTrial
  refine ifCases _ hp.nodes.nodup ?_ ?_
  · intro D δ σ s e
    have ok j := of_decide_eq_true (e j)
    simp only [ok,if_true]
    refine (tinyScalarAt moveJob (hr.sub s) ((hp.vector hg).sub s)
      ((hp.nodes.sub s).distinct ok)).bind ?_
    intro Z ζ ρ t b hb
    exact Makes.pure (Reads.whenSome (ha.sub (s.trans t)) hb)
  · intro D δ σ s e
    have bad j := of_decide_eq_false (e j)
    simp only [bad,if_false]
    exact Makes.pure Reads.none

def tinyScalars (hI : Width γ I) (hr : N γ r) (hg : V γ G) :
    Makes γ (fun w => Job.tinyScalars (r w) (G w)) (fun _ => opt idx) := by
  let norm : ∀ w, Image (Five (I w)) := fun _ => idx
  letI : ∀ w, Ix (Five (I w)) := fun w => paddingFirst (Five (I w))
  refine scan (f := fun w => Job.tinyScalarTrial (r w) (G w)) (R := norm) hI.padded ?_
  intro D δ σ s a ha
  exact tinyScalarTrial moveJob (hI.sub s) (hr.sub s) (hg.sub s) (Index.unpad ha (hI.sub s))

def tinyEdgeTrial {a : ∀ w, Directed (I w)} (hI : Width γ I) (hr : N γ r)
    (hg : V γ G) (ha : Index γ a) :
    Makes γ (fun w => Job.tinyEdgeTrial (r w) (G w) (a w)) (fun _ => opt idx) := by
  obtain ⟨hi,hj,hp⟩ := ha.directed hI
  unfold Job.tinyEdgeTrial
  refine ifCases _ (hp.endpoints hi hj).nodup ?_ ?_
  · intro D δ σ s e
    have ok j := of_decide_eq_true (e j)
    simp only [ok,if_true]
    refine (tinyPairAt moveJob (hr.sub s) ((hp.vector hg).sub s) (hi.sub s) (hj.sub s)
      (((hp.endpoints hi hj).sub s).distinct ok)).bind ?_
    intro Z ζ ρ t b hb
    exact Makes.pure (Reads.whenSome (ha.sub (s.trans t)) (Bit.and (Bit.not hb.left) hb.right.left))
  · intro D δ σ s e
    have bad j := of_decide_eq_false (e j)
    simp only [bad,if_false]
    exact Makes.pure Reads.none

def tinyDirected (hI : Width γ I) (hr : N γ r) (hg : V γ G) :
    Makes γ (fun w => Job.tinyDirected (r w) (G w)) (fun _ => opt idx) := by
  unfold Job.tinyDirected
  refine scan hI.directed ?_
  intro D δ σ s a ha
  exact tinyEdgeTrial moveJob (hI.sub s) (hr.sub s) (hg.sub s) ha

end Makes
end SymbolicRank.Indexed
