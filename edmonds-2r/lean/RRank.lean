import RFactor
import RScalar
import RSum
import URank

/-!
# The first-order rank loop

Only the current point is loop carried. The factors and the original
sheets are read from the outer environment at every pass. The common
interaction matrix is built once per pass, before scanning the entries.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev rankResult {I J K : Type} [Ix I] [Ix J] [Ix K] : Image (RankAnswer I J K) :=
  fun a => both (number a.rank) (both (vec idx a.rows)
    (both (vec idx a.cols) (vec wire a.point)))

namespace Makes
variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot}
    {B : ∀ w, I w → Matrix (J w) (K w) Slot}
    {x : ∀ w, I w → Slot} {z : ∀ w, UpdateSlots (I w) (J w) (K w)}
    {solver : ∀ w, ScalarJob (I w)} {n : E → ℕ}

def firstEntry {r : ∀ w, J w → K w → Network (I w)}
    (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (hr : Reads γ (fun w => family (r w))) (hl : ScalarCode γ solver) :
    Makes γ (fun w => Job.firstEntry (r w) (solver w)) (fun _ => opt (vec wire)) := by
  unfold Job.firstEntry
  refine scan (hj.prod hk) ?_
  intro D δ σ s i a
  have k := hk.sub s
  exact hl s _ ((hr.sub s).entry (hi.sub s) k (a.fst k) (a.snd k))

variable [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]

def rankPass (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hz : Reads γ (fun w => factors (z w)))
    (hx : Reads γ (fun w => vec wire (x w))) (hl : ScalarCode γ solver) :
    Makes γ (fun w => Job.rankPass (A w) (B w) (z w) (x w) (solver w))
      (fun _ => either rankResult (vec wire)) := by
  unfold Job.rankPass
  refine (eval hi hj hk ha hb hx.vec).bind ?_
  intro D δ σ s m hm
  refine (elim (hj.sub s) (hk.sub s) hm).bind ?_
  intro Z ζ ρ t e he
  have v := s.trans t
  refine (entries (hi.sub v) (hj.sub v) (hk.sub v) (hz.sub v)
    ((hm.sub t).mat (hk.sub v)) (he.right.right.right.mat (hj.sub v))).bind ?_
  intro T ε τ u r hr
  have d := v.trans u
  refine (firstEntry (hi.sub d) (hj.sub d) (hk.sub d) hr (hl.sub d)).bind ?_
  intro B β π l a h
  refine option h ?_ ?_
  · intro L ξ f p ee
    simp only [ee]
    have q := u.trans (l.trans p)
    have b := he.sub q
    refine Makes.pure (Reads.inl (R := fun _ => rankResult) (S := fun _ => vec wire) ?_)
    exact b.left.join (b.right.left.join (b.right.right.left.join (hx.sub (v.trans q))))
  · intro L ξ f p y ee hy
    simp only [ee]
    exact Makes.pure (Reads.inr (R := fun _ => rankResult) (S := fun _ => vec wire) hy)

def runRank (hi : Width γ I) (hj : Width γ J) (hk : Width γ K) (hn : Num γ n)
    (ha : M γ A) (hb : Sheets γ B) (hz : Reads γ (fun w => factors (z w)))
    (hx : Reads γ (fun w => vec wire (x w))) (hl : ScalarCode γ solver) :
    Makes γ (fun w => Job.runRank (A w) (B w) (z w) (solver w) (n w) (x w))
      (fun _ => rankResult) := by
  refine Makes.loop (Y := fun w _ => I w → Slot)
    (fun w => Job.runRank (A w) (B w) (z w) (solver w))
    (fun _ _ => vec wire) hn x hx ?_ ?_
  · intro D δ σ s c hc
    simp only [Job.runRank]
    have rows := Reads.emptyPivots δ (fun w => J (σ w))
    have cols := Reads.emptyPivots δ (fun w => K (σ w))
    exact Makes.pure ((Num.lit 0).join (rows.join (cols.join hc)))
  · intro D δ σ s k _ c hc
    simp only [Job.runRank]
    refine Begin.start ?_
    refine Part.bind (rankPass (hi.sub s) (hj.sub s) (hk.sub s) (ha.sub s) (hb.sub s)
      (hz.sub s) hc (hl.sub s)) ?_
    intro Z ζ ρ t b h
    refine Part.either h ?_ ?_
    · intro T ε τ u a e a'
      simp only [e]
      exact Part.done a'
    · intro T ε τ u v e hv
      simp only [e]
      have m := t.trans u
      refine Part.bind (vadd (hi.sub (s.trans m)) (hc.vec.sub m) hv.vec) ?_
      intro L ξ π l w hw
      exact Part.more w hw

def rankLoop (hi : Width γ I) (hj : Width γ J) (hk : Width γ K) (hn : Num γ n)
    (ha : M γ A) (hb : Sheets γ B) (hl : ScalarCode γ solver) :
    Makes γ (fun w => Job.rankLoop (n w) (A w) (B w) (solver w)) (fun _ => rankResult) := by
  unfold Job.rankLoop
  refine (factor hi hj hk hb).bind ?_
  intro D δ σ s z hz
  exact runRank (hi.sub s) (hj.sub s) (hk.sub s) (hn.succ.sub s) (ha.sub s) (hb.sub s)
    hz (Reads.vecZero δ _) (hl.sub s)

end Makes
end SymbolicRank.Indexed
