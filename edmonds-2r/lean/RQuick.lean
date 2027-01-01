import RTinyJobFlags
import RLoop
import UQuick

/-!
# The two early vanishing checks

Empty supports are recognized by a scan of Boolean cells. The second
test inspects the direct terms and the two columns of each included
block. The mask is checked before reading the corresponding scalars.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {r : ∀ w, Network (I w)} {S : ∀ w, Mask (I w)}

def blank (hI : Width γ I) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.blank (S w)) (fun _ => bit) := by
  unfold Job.blank
  exact every hI (fun s i hi => Makes.pure (Bit.not (hs s i hi)))

def quickDot {i : ∀ w, I w} {v : ∀ w, I w × Bool → Slot}
    (hr : N γ r) (hi : Index γ i) (hv : V γ v) :
    Makes γ (fun w => Job.quickDot (r w) (i w) (v w)) (fun _ => bit) := by
  unfold Job.quickDot
  refine (tinyDot (hr.out.get (hi.channel false)) (hr.out.get (hi.channel true))
    (hv.get (hi.channel false)) (hv.get (hi.channel true))).bind ?_
  exact fun _ _ h => isZero h

def quickDirect (hI : Width γ I) (hr : N γ r) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.quickDirect (r w) (S w)) (fun _ => bit) := by
  unfold Job.quickDirect
  refine every hI ?_
  intro D δ σ s i hi
  refine ifCases _ (hs s i hi) ?_ ?_
  · intro Z ζ ρ t yes
    simp only [yes,if_true]
    have net' := hr.sub (s.trans t)
    exact quickDot net' (hi.sub t) net'.inp
  · intro Z ζ ρ t no
    simp only [no,Bool.false_eq_true,if_false]
    exact Makes.pure (Bit.const true)

def quickRows (hI : Width γ I) (hr : N γ r) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.quickRows (r w) (S w)) (fun _ => bit) := by
  unfold Job.quickRows
  have h := hI.prod Width.bool
  refine every (hI.prod h) ?_
  intro D δ σ s a ha
  have hi := ha.fst (h.sub s)
  have hj := ha.snd (h.sub s)
  refine ifCases _ (Bit.and (hs s _ hi) (hs s _ (hj.fst Width.bool))) ?_ ?_
  · intro Z ζ ρ t yes
    simp only [yes,if_true]
    have net' := hr.sub (s.trans t)
    exact quickDot net' (hi.sub t) (net'.coeff.col (hj.sub t))
  · intro Z ζ ρ t no
    simp only [no,Bool.false_eq_true,if_false]
    exact Makes.pure (Bit.const true)

def quick (hI : Width γ I) (hr : N γ r) (hs : VRead γ (fun _ => bit) S) :
    Makes γ (fun w => Job.quick (r w) (S w)) (fun _ => bit) := by
  unfold Job.quick
  refine (blank hI hs).bind ?_
  intro D δ σ s b hb
  refine ifCases _ hb ?_ ?_
  · intro Z ζ ρ t yes
    simp only [yes,if_true]
    exact Makes.pure (Bit.const true)
  · intro Z ζ ρ t no
    simp only [no,Bool.false_eq_true,if_false]
    have u := s.trans t
    refine (quickDirect (hI.sub u) (hr.sub u) (hs.sub u)).bind ?_
    intro B β τ k d hd
    refine ifCases _ hd ?_ ?_
    · intro C χ ν l ok
      simp only [ok,if_true]
      have p := u.trans (k.trans l)
      exact quickRows (hI.sub p) (hr.sub p) (hs.sub p)
    · intro C χ ν l bad
      simp only [bad,Bool.false_eq_true,if_false]
      exact Makes.pure (Bit.const false)

end SymbolicRank.Indexed.Makes
