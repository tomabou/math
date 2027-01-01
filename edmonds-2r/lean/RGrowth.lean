import RTerminals
import RTinyJobAction
import UGrowth

/-!
# Selecting a terminal and testing a translation

Each lookup in a mask or a grid uses one address. Searching for a
terminal and searching along a line are both bounded scans. A call
to a lower level of activation uses an already realized procedure.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe

def LocalCode {E : Type} (γ : Env E) {I : E → Type} [∀ w, Ix (I w)]
    (lower : ∀ w, LocalSolver (I w)) :=
  ∀ ⦃D : Type⦄ ⦃δ : Env D⦄ ⦃σ : D → E⦄, Pull γ δ σ →
    ∀ (r : ∀ j, Network (I (σ j))) (S : ∀ j, Mask (I (σ j))),
      N δ r → VRead δ (fun _ => bit) S →
      Makes δ (fun j => lower (σ j) (r j) (S j)) (fun _ => opt (vec wire))

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {lower : ∀ w, LocalSolver (I w)}

def LocalCode.sub {D : Type} {δ : Env D} {σ : D → E}
    (hl : LocalCode γ lower) (s : Pull γ δ σ) :
    LocalCode δ (fun w => lower (σ w)) := fun {_ _ _} t => hl (s.trans t)

def toAction {I : Type} : Stage I → Action I
  | .miss => .absent
  | .hit v => .hit v
  | .grow v => .shift v

abbrev stage {I : Type} [Ix I] : Image (Stage I) :=
  fun a => TinyAction.stamp (vec wire) (toAction a)

namespace Makes
variable [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {S T : ∀ w, Mask (I w)} {z : ∀ w, I w → Slot}
    {q : E → ℕ} {G : ∀ w, Fin (q w) → Slot} {j : ∀ w, I w}

def checkLine {c : E → Slot} (hi : Width γ I) (hr : N γ r) (o : Bool)
    (hj : Index γ j) (hz : V γ z) (hc : Wire γ c) :
    Makes γ (fun w => Job.checkLine (r w) o (j w) (z w) (c w))
      (fun _ => opt (vec wire)) := by
  unfold Job.checkLine
  refine (vscale hi hc hz).bind ?_
  intro D δ σ s v hv
  refine (move (hi.sub s) (hr.sub s) hv.vec).bind ?_
  intro Z ζ ρ t x hx
  refine option hx ?_ ?_
  · intro T ε τ u e
    simp only [e]
    exact Makes.pure Reads.none
  · intro T ε τ u a e ha
    simp only [e]
    have w := s.trans (t.trans u)
    have d := hi.sub w
    have n := ha.left.net d
    refine (retain d (hr.sub w) n).bind ?_
    intro B β f p b hb
    refine (tinyLive (d.sub p) (n.sub p) o (hj.sub (w.trans p))).bind ?_
    intro L ξ l g y hy
    exact Makes.pure ((Bit.and (hb.sub g) hy).ite (R := fun _ => opt (vec wire))
      (hv.sub (t.trans (u.trans (p.trans g)))).some Reads.none)

def findLine (hi : Width γ I) (hq : Num γ q) (hr : N γ r) (o : Bool)
    (hj : Index γ j) (hz : Reads γ (fun w => vec wire (z w))) (hg : V γ G) :
    Makes γ (fun w => Job.findLine (r w) o (j w) (z w) (G w))
      (fun _ => vec wire) := by
  unfold Job.findLine
  refine (scan (R := fun _ => vec wire) (I := fun w => Fin (q w))
    (f := fun w i => Job.checkLine (r w) o (j w) (z w) (G w i)) hq ?_).bind ?_
  · intro D δ σ s i a
    exact checkLine (hi.sub s) (hr.sub s) o (hj.sub s) (hz.vec.sub s) (hg s i a)
  · intro D δ σ s a ha
    exact Makes.pure (ha.getD (hz.sub s))

def tryTerminal {i : ∀ w, I w × Bool} (hi : Width γ I) (hq : Num γ q)
    (hr : Reads γ (fun w => net (r w))) (o : Bool)
    (hs : VRead γ (fun _ => bit) S) (ht : VRead γ (fun _ => bit) T)
    (hg : V γ G) (hl : LocalCode γ lower) (a : Index γ i) :
    Makes γ (fun w => Job.tryTerminal (r w) o (S w) (T w) (G w) (lower w) (i w))
      (fun _ => opt (vec wire)) := by
  unfold Job.tryTerminal
  have j := a.fst Width.bool
  refine ifCases _ (Bit.and (hs.get j) (Bit.not (ht.get j))) ?_ ?_
  · intro D δ σ s active
    simp only [active,if_true]
    refine (findProbe (hi.sub s) (hq.sub s) (hr.sub s) o (ht.sub s) (a.sub s) (hg.sub s)).bind ?_
    intro T ε τ t y hy
    have u := s.trans t
    refine (hl u y _ (hy.probe (hi.sub u)) (ht.sub u)).bind ?_
    intro Z ζ ρ l b hb
    refine option hb ?_ ?_
    · intro B β f p e
      simp only [e]
      exact Makes.pure Reads.none
    · intro B β f p z e hz
      simp only [e]
      have v := u.trans (l.trans p)
      refine (findLine (hi.sub v) (hq.sub v) ((hr.net hi).sub v) o
        (j.sub v) hz (hg.sub v)).bind ?_
      exact fun _ _ result => Makes.pure result.some
  · intro D δ σ s inactive
    simp only [inactive,Bool.false_eq_true,if_false]
    exact Makes.pure Reads.none

def round (hi : Width γ I) (hq : Num γ q) (hr : Reads γ (fun w => net (r w)))
    (o : Bool) (hs : VRead γ (fun _ => bit) S) (hg : V γ G) (hl : LocalCode γ lower) :
    Makes γ (fun w => Job.round (r w) o (S w) (G w) (lower w)) (fun _ => stage) := by
  unfold Job.round
  refine (liveMask hi (hr.net hi) o hs).bind ?_
  intro D δ σ s T ht
  refine (hl s _ T ((hr.net hi).sub s) ht.vec).bind ?_
  intro Z ζ ρ t a ha
  refine option ha ?_ ?_
  · intro B β τ l e
    simp only [e]
    have u := t.trans l
    have v := s.trans u
    refine (scan (R := fun _ => vec wire)
      (f := fun j => Job.tryTerminal (r (σ (ρ (τ j)))) o (S (σ (ρ (τ j))))
        (T (ρ (τ j))) (G (σ (ρ (τ j)))) (lower (σ (ρ (τ j)))))
      ((hi.sub v).prod Width.bool) ?_).bind ?_
    · intro C χ f p x hx
      have m := v.trans p
      exact tryTerminal (hi.sub m) (hq.sub m) (hr.sub m) o (hs.sub m)
        (ht.vec.sub (u.trans p)) (hg.sub m) (hl.sub m) hx
    · intro C χ f p b hb
      refine option hb ?_ ?_
      · intro L ξ π g he
        simp only [he]
        exact Makes.pure (Reads.absentAction ξ (fun _ => vec wire))
      · intro L ξ π g c he hc
        simp only [he]
        exact Makes.pure (Reads.shiftAction (H := fun _ => vec wire) hc)
  · intro B β τ l v e hv
    simp only [e]
    exact Makes.pure (Reads.hitAction (H := fun _ => vec wire) hv)

end Makes
end SymbolicRank.Indexed
