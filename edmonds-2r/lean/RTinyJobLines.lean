import RTinyJobScans
import RMatrix
import UTinyLines

/-!
# The line search

Each candidate is tabulated by scalar multiplication. Its support
is known from the three-piece tuple, so all preservation tests use
the same bounded expressions for the block restrictions.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform Uniform.ShortProbe

variable (moveJob : TinyMoves) {E : Type} {γ : Env E} {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {z : ∀ w, I w → Slot} {i j : ∀ w, I w}
    {W : ∀ w, List (I w)} {G : E → Fin 42 → Slot} {a : ∀ w, Directed (I w)}
include moveJob

def tinyKeep {b : ∀ w, I w × I w} (hI : Width γ I)
    (hr : N γ r) (hz : V γ z) (h : Nodes γ W) (hb : Index γ b) :
    Makes γ (fun w => Job.tinyKeep (r w) (z w) (W w) (b w)) (fun _ => bit) := by
  unfold Job.tinyKeep
  refine (tinyPairAt moveJob hr hz (hb.fst hI) (hb.snd hI)
    ((h.cons (hb.snd hI)).cons (hb.fst hI)).clean).bind ?_
  exact fun _ _ f => Makes.pure f.right.right

def tinyLineAt (hI : Width γ I) (hr : N γ r) (hz : V γ z) (h : Nodes γ W)
    (hi : Index γ i) (hj : Index γ j) :
    Makes γ (fun w => Job.tinyLineAt (r w) (z w) (W w) (i w) (j w)) (fun _ => bit) := by
  unfold Job.tinyLineAt
  refine (tinyPairAt moveJob hr hz hi hj ((h.cons hj).cons hi).clean).bind ?_
  intro D δ σ s f hf
  refine (every (f := fun w => Job.tinyKeep (r (σ w)) (z (σ w)) (W (σ w)))
    ((hI.prod hI).sub s) ?_).bind ?_
  · intro Z ζ ρ t b hb
    have u := s.trans t
    exact tinyKeep moveJob (hI.sub u) (hr.sub u) (hz.sub u) (h.sub u) hb
  · intro Z ζ ρ t keep hk
    exact Makes.pure (Bit.and (hf.right.left.sub t) hk)

def tinyLineProbe {c : E → Slot} (hI : Width γ I) (hr : N γ r)
    (hg : V γ G) (ha : Index γ a) (hc : Wire γ c) :
    Makes γ (fun w => Job.tinyLineProbe (r w) (G w) (a w) (c w))
      (fun _ => opt (vec wire)) := by
  obtain ⟨hi,hj,h⟩ := ha.directed hI
  unfold Job.tinyLineProbe
  refine (vscale hI hc (h.vector hg)).bind ?_
  intro D δ σ s v hv
  refine (tinyLineAt moveJob (hI.sub s) (hr.sub s) hv.vec
    (h.nodes.sub s) (hi.sub s) (hj.sub s)).bind ?_
  intro Z ζ ρ t b hb
  exact Makes.pure (Reads.whenSome (hv.sub t) hb)

def tinyLines {q : E → ℕ} {T : ∀ w, Fin (q w) → Slot}
    (hI : Width γ I) (hq : Num γ q) (hr : N γ r)
    (hg : V γ G) (ht : V γ T) (ha : Index γ a) :
    Makes γ (fun w => Job.tinyLines (r w) (G w) (T w) (a w))
      (fun _ => opt (vec wire)) := by
  unfold Job.tinyLines
  refine scan (I := fun w => Fin (q w)) hq ?_
  intro D δ σ s k hk
  exact tinyLineProbe moveJob (hI.sub s) (hr.sub s) (hg.sub s) (ha.sub s) (ht s k hk)

end SymbolicRank.Indexed.Makes
