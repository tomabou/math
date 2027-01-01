import RMatrix
import RElim
import UMove

/-!
# Network translation on indexed arrays

Translation forms the denominator, runs the pivot search, and constructs
the updated matrices and vectors with the same elementary operations.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
namespace Makes

variable {E : Type} {γ : Env E} {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {z : ∀ w, I w → Slot}

def denominator (hi : Width γ I) (hr : N γ r) (hz : V γ z) :
    Makes γ (fun w => Job.denominator (r w) (z w)) (fun _ => mat) := by
  unfold Job.denominator
  refine matrix (hi.prod Width.bool) (hi.prod Width.bool) ?_
  intro D δ σ s i j a b
  refine (mul (hz s _ (a.fst Width.bool)) (hr.coeff s i j a b)).bind ?_
  intro Z ζ ρ t u hu
  refine subGate ?_ hu
  simpa only [decide_eq_true_eq] using
    Wire.choose ((Index.eq a b).sub t) Wire.one Wire.zero

omit [∀ w, DecidableEq (I w)] in
def applyK {k : ∀ w, Matrix (I w × Bool) (I w × Bool) Slot}
    (hi : Width γ I) (hr : N γ r) (hz : V γ z) (hk : M γ k) :
    Makes γ (fun w => Job.applyK (r w) (z w) (k w)) (fun _ => pair net wire) := by
  unfold Job.applyK
  have d := hi.prod Width.bool
  refine (mm d d d hr.coeff hk).bind ?_
  intro D δ σ s c hc
  have d' := d.sub s
  refine (vm d' d' (hr.out.sub s) (hk.sub s)).bind ?_
  intro Z ζ ρ t a ha
  have v := s.trans t
  refine (tab (R := fun _ => wire) (f := fun w i =>
    Job.mul (z (σ (ρ w)) i.1) ((r (σ (ρ w))).inp i)) (d.sub v)
    (fun u i e => mul (hz (v.trans u) _ (e.fst Width.bool)) (hr.inp (v.trans u) i e))).bind ?_
  intro T ε τ u x hx
  have w := v.trans u
  refine (mv (d.sub w) (d.sub w) ((hc.mat d').sub (t.trans u)) hx.vec).bind ?_
  intro L ξ l g y hy
  refine (vadd (d.sub (w.trans g)) (hr.inp.sub (w.trans g)) hy.vec).bind ?_
  intro B β f p b hb
  refine (dot (d.sub (w.trans (g.trans p))) (ha.vec.sub (u.trans (g.trans p)))
    (hx.vec.sub (g.trans p))).bind ?_
  intro H η j a' h hh
  have e := p.trans a'
  have e' := u.trans (g.trans e)
  exact Makes.pure (((hc.sub (t.trans e')).join ((ha.sub e').join (hb.sub a'))).join hh)

def move (hi : Width γ I) (hr : N γ r) (hz : V γ z) :
    Makes γ (fun w => Job.move (r w) (z w)) (fun _ => opt (pair net wire)) := by
  unfold Job.move
  refine (denominator hi hr hz).bind ?_
  intro D δ σ s d hd
  refine (squareInv ((hi.sub s).prod Width.bool) hd).bind ?_
  intro Z ζ ρ t k hk
  refine Makes.option hk ?_ ?_
  · intro T ε τ u h
    simp only [h]
    exact Makes.pure Reads.none
  · intro T ε τ u y h hy
    simp only [h]
    have v := s.trans (t.trans u)
    have w := hi.sub v
    refine (applyK w (hr.sub v) (hz.sub v) (hy.mat (w.prod Width.bool))).bind ?_
    intro B β f p b hb
    exact Makes.pure hb.some

end Makes
end SymbolicRank.Indexed
