import FastLDMI.ReductionAudit.Accumulator
import LDMI.Summation

/-! # Range and mask sums computed in Matoya's scalar language -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

variable [DecidableEq I] [Fintype I]

theorem length_card (d : Axis I) : d.len = Fintype.card I := by
  rw [Axis.len,← List.toFinset_card_of_nodup d.nodup,d.complete,Finset.card_univ]

namespace OK

variable {u : A × I → ℚ} {p : Prog m a i u} {v : Range m I} {W : ℕ}

theorem sumAll (d : ∀ j, OK L p (x,j))
    (w : ∀ j, Fits W (u (x,j))) (b : Fintype.card I * W ≤ L) :
    OK L (p.sumAll v) x := by
  unfold Prog.sumAll
  apply OK.congr
  apply OK.fit
  apply Safe.sum (f := u) (nil _ _) w
  · intro z i k hz h
    apply OK.plus_of (U := k) (V := W)
    · exact OK.silent rfl
    · exact OK.seq (OK.silent rfl) (d i)
    · exact hz
    · exact w i
    · exact h
  · rwa [length_card]

theorem sumOn {s : A → Finset I} {q : Prog m b j s}
    (d : ∀ j, OK L p (x,j)) (e : OK L q x)
    (w : ∀ j, Fits W (u (x,j))) (b : Fintype.card I * W ≤ L) :
    OK L (p.sumOn v q) x := by
  unfold Prog.sumOn
  apply OK.congr
  apply OK.fit
  apply OK.sumAll _ _ b
  · intro j
    apply OK.ite _ (d _) (OK.nil _ _)
    have h : OK L (q.up I) (x,j) := OK.seq (OK.silent rfl) e
    exact OK.act (h.pair (OK.silent rfl)) trivial
  · intro j
    split
    · exact w j
    · exact Fits.zero

end OK

end FastLDMI.ReductionAudit
