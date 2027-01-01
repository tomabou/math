import RTinyJob
import RQuick
import UActive

/-!
# Masked active networks in the first-order language

The two dummy channels of a padded network are expressed by Boolean
selection of literal addresses. The call to the active solver preserves
the ambient indices. Only the final answer requires a tabulation to
zero out coordinates outside the live mask.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {r : ∀ w, Network (I w)} {S : ∀ w, Mask (I w)}

def Index.asBit {b : E → Bool} (h : Index γ b) : Bit γ b := by
  refine Simple.congr h ?_
  intro w
  change Word.num (Ix.equiv (b w)).val = Word.flag (b w)
  cases b w <;> rfl

def N.pad (hr : N γ r) (hs : VRead γ (fun _ => bit) S) :
    N γ (fun w => (r w).pad (S w)) := by
  constructor
  · intro D δ σ s i j hi hj
    exact Wire.choose (Bit.and (hs s _ (hi.fst Width.bool)) (hs s _ (hj.fst Width.bool)))
      (hr.coeff s i j hi hj) Wire.zero
  · intro D δ σ s i hi
    exact Wire.choose (hs s _ (hi.fst Width.bool)) (hr.out s i hi)
      (Wire.choose (hi.snd Width.bool).asBit Wire.one Wire.zero)
  · intro D δ σ s i hi
    exact Wire.choose (hs s _ (hi.fst Width.bool)) (hr.inp s i hi)
      (Wire.choose (hi.snd Width.bool).asBit Wire.zero Wire.one)

namespace Makes
variable [∀ w, DecidableEq (I w)] {n q : E → ℕ} {G : ∀ w, Fin (q w) → Slot}

def active (hI : Width γ I) (hN : Num γ n) (hq : Num γ q)
    (hr : N γ r) (hg : V γ G) (hs : VRead γ (fun _ => bit) S)
    (large : ∀ w, 42 ≤ q w) :
    Makes γ (fun w => Job.active (n w) (G w) (large w) (r w) (S w))
      (fun _ => opt (vec wire)) := by
  unfold Job.active
  refine (quick hI hr hs).bind ?_
  intro D δ σ s b hb
  refine ifCases _ hb ?_ ?_
  · intro Z ζ ρ t yes
    simp only [yes,if_true]
    exact Makes.pure Reads.none
  · intro Z ζ ρ t no
    simp only [no,Bool.false_eq_true,if_false]
    have u := s.trans t
    refine (tiny (hI.sub u) (hN.sub u) (hq.sub u) ((hr.pad hs).sub u)
      (hg.sub u) (fun w => large (σ (ρ w)))).bind ?_
    intro B β τ k a ha
    refine option ha ?_ ?_
    · intro C χ ν l fail
      simp only [fail]
      exact Makes.pure Reads.none
    · intro C χ ν l v ok hv
      simp only [ok]
      have d := u.trans (k.trans l)
      refine (tab (R := fun _ => wire) (f := fun w i =>
        Pure.pure (if S (σ (ρ (τ (ν w)))) i then v w i else 0)) (hI.sub d) ?_).bind ?_
      · intro A α π p i hi
        exact Makes.pure (Wire.choose (hs (d.trans p) i hi) (hv.vec p i hi) Wire.zero)
      · exact fun _ _ result => Makes.pure result.some

end Makes
end SymbolicRank.Indexed
