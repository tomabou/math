import NR53.StrandViewCost
import NR53.StrandMakeCost
import NR53.CueFlat

/-! Decode a winner using four table reads, and charge separately for finding its component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

theorem fixed_choose {v : X → Tally} {k : X → ℕ} (z : Fixed F v) (l : Fixed F k) :
    Fixed F (fun j => choose (v j) (k j)) :=
  let a := z.fst.get l
  let b := z.snd.fst.get l
  Fixed.by_test (a.eq (.num 0)) (Fixed.by_test (b.eq (.num 0)) (z.snd.snd.fst.get l) b) a

theorem fixed_flag {v : X → Tally} {k i : X → ℕ}
    (z : Fixed F v) (l : Fixed F k) (p : Fixed F i) :
    Fixed F (fun j => flag (v j) (k j) (i j)) :=
  ((z.snd.snd.snd.get l).eq (.num 0)).either ((fixed_choose z l).eq (p.inc (.num 1))).neg

theorem paid_decide (u : Paid F r Z T) (i : Paid F r K T)
    (h : Budget T) (l : ∀ j, ((Z j).1.2:ℝ) ≤ T j) :
    Paid F r (fun j => decideAt (Z j) (K j)) T := by
  have b := Union.paid_find u.snd.fst u.fst.snd i h l
  exact (u.snd.snd.pair (b.pair i)).thenFixed
    (fixed_flag Fixed.left Fixed.right.fst Fixed.right.snd) h

theorem fixed_edits {a : X → Strip F} {i u v : X → ℕ} {b c : X → Bool}
    (s : Fixed F a) (r : Fixed F i) (p : Fixed F u) (q : Fixed F v)
    (x : Fixed F b) (y : Fixed F c) :
    Fixed F (fun j => edits (a j) (i j) (u j) (v j) (b j) (c j)) := by
  have l := s.snd.snd.get r
  have e := fixed_bent s r
  have j := (Fixed.num 0).lt q
  have t := s.fst.snd.snd.fst
  exact ((e.both x.neg).pair r).pair
    (((e.both y).pair l.fst).pair (j.pair
      ((j.both (q.lt p)).branch (q.pair (t.get l.fst)) (p.pair (t.get r)))))

end NR53.Reserve.Strand
