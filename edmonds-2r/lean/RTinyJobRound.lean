import RTinyJobLines
import RTinyJobFinish

/-!
# A round and the update of the cumulative centre

The round returns a tag and a handle. On a scalar hit the handle is a
tuple index, so the only full tabulation needed to add that point is
the one already present in Job.vadd. On a shift, the line search has
already tabulated the increment.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform Uniform.ShortProbe TinyAction

variable (moveJob : TinyMoves) {E : Type} {γ : Env E} {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {z : ∀ w, I w → Slot}
    {G : E → Fin 42 → Slot} {q : E → ℕ} {T : ∀ w, Fin (q w) → Slot}
include moveJob

def tinyRound (hI : Width γ I) (hq : Num γ q) (hr : N γ r)
    (hg : V γ G) (ht : V γ T) :
    Makes γ (fun w => Job.tinyRound (r w) (G w) (T w))
      (fun w => stamp (sparse (G w))) := by
  unfold Job.tinyRound
  refine (tinyScalars moveJob hI hr hg).bind ?_
  intro D δ σ s a ha
  refine option ha ?_ ?_
  · intro Z ζ ρ t e
    simp only [e]
    have u := s.trans t
    refine (tinyDirected moveJob (hI.sub u) (hr.sub u) (hg.sub u)).bind ?_
    intro B β τ k b hb
    refine option hb ?_ ?_
    · intro C χ ν l no
      simp only [no]
      exact Makes.pure (Reads.absentAction _ _)
    · intro C χ ν l x yes hx
      simp only [yes]
      have p := u.trans (k.trans l)
      refine (tinyLines moveJob (hI.sub p) (hq.sub p) (hr.sub p) (hg.sub p) (ht.sub p) hx).bind ?_
      intro A α μ m ans result
      refine option result ?_ ?_
      · intro X ξ π n fail
        simp only [fail]
        exact Makes.pure (Reads.absentAction _ _)
      · intro X ξ π n v ok hv
        simp only [ok]
        exact Makes.pure (Reads.shiftAction hv)
  · intro Z ζ ρ t x e hx
    simp only [e]
    exact Makes.pure (Reads.hitAction (Reads.sparse hx (fun w => G (σ (ρ w)))))

def tinyBody (hI : Width γ I) (hq : Num γ q) (hr : N γ r)
    (hg : V γ G) (ht : V γ T) (hz : V γ z) :
    Makes γ (fun w => body (r w) (G w) (T w) (z w))
      (fun _ => stamp (vec wire)) := by
  unfold body
  refine (moveJob hI hr hz).bind ?_
  intro D δ σ s a ha
  refine option ha ?_ ?_
  · intro Z ζ ρ t e
    simp only [e]
    exact Makes.pure (Reads.absentAction _ _)
  · intro Z ζ ρ t b e hb
    simp only [e]
    have u := s.trans t
    have h := hI.sub u
    refine (tinyRound moveJob h (hq.sub u) (hb.left.net h) (hg.sub u) (ht.sub u)).bind ?_
    intro B β τ k c hc
    refine action hc ?_ ?_ ?_
    · intro C χ ν l stop
      simp only [stop]
      exact Makes.pure (Reads.absentAction _ _)
    · intro C χ ν l x hit hx
      simp only [hit]
      have p := u.trans (k.trans l)
      have view := hx.sparseView (hI.sub p) (hg.sub p)
      refine (vadd (hI.sub p) (hz.sub p) view).bind ?_
      exact fun _ _ sum => Makes.pure (Reads.hitAction sum)
    · intro C χ ν l x shift hx
      simp only [shift]
      have p := u.trans (k.trans l)
      refine (vadd (hI.sub p) (hz.sub p) hx.vec).bind ?_
      exact fun _ _ sum => Makes.pure (Reads.shiftAction sum)

end SymbolicRank.Indexed.Makes
