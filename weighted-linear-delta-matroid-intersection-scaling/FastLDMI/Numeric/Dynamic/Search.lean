import FastLDMI.Numeric.Dynamic.Rules

/-!
# Cost of a search and alignment

The batch report used here is the one witnessed by the timed batch,
even if the same output admits several mathematical decompositions.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)

include rules


theorem align_cost (g : E.Good x A b) (active : C.active z x)
    (cap : C.height x ≤ E.peak + 2*E.data.M)
    (h : E.Align x y a) :
    C.active z y ∧ C.height y ≤ C.height x ∧ a.physical + C.reserve z y ≤ C.reserve z x + fee*E.data.M := by
  cases h with
  | go run => simpa only [alignClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add] using rules.align g active cap run

theorem raw_search (s : E.System A b) (n : E.Normal x A b) (active : C.active z x) (cap : C.height x ≤ E.peak)
    (flags : E.flagged z x) :
    ∃ v p q r, E.call x (searchRequest z) v p ∧
      E.Good ⟨x.tree,v⟩ A b ∧ E.Receipt b z x ⟨x.tree,v⟩ q r ∧
      C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
        p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
        fee*stageWeight E.data.M u z ⟨q,r,0⟩ := by
  cases hi : z.high with
  | true =>
    have seen := flags hi
    obtain ⟨v,p,h,k,_⟩ := s.logic.batch n.stored n.valid seen
    obtain ⟨on,ht,r,tr,cost⟩ := rules.batch n active cap hi seen h
    obtain ⟨ok,f⟩ := n.valid.marked seen tr
    obtain ⟨q,zq,fix,flip⟩ := n.valid.batch_bill seen tr
    have batch := tr.batch s.four
    obtain ⟨_,d,_,_,flips⟩ := batch.total s.layout n.valid.lower.nonneg
    have bound := card_le_univ d
    refine ⟨v,p,q,r,?_,⟨k,ok⟩,⟨zq,fix,by omega,Subset.rfl,fun _ => f,
      fun _ => batch.ended,by simp [hi],fun _ => tr,fun _ => flip⟩,on,ht,?_⟩
    · simp only [searchRequest,hi,if_true]
      exact h
    · simpa only [stageWeight,hi,if_true] using cost
  | false =>
    obtain ⟨v,p,q,r,h,k,receipt⟩ := s.raw_search n.toGood flags
    have work := h
    simp only [searchRequest,hi,Bool.false_eq_true,if_false] at work
    obtain ⟨on,ht,cost⟩ := rules.consume n active cap hi work
    have le : changed (E.face x).marks (E.views.face v).marks ≤ q.up + q.down :=
      changed_bound receipt.events
    refine ⟨v,p,q,r,h,k,receipt,on,ht,cost.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ ?_) _)⟩
    rw [below_eq hi]
    have := seek_le hi E.data.M u 0
    dsimp only
    omega

theorem search (s : E.System A b) (n : E.Normal x A b) (active : C.active z x) (cap : C.height x ≤ E.peak)
    (flags : E.flagged z x) :
    ∃ y a q r, E.Search z x y a ∧ E.Normal y A b ∧ E.Receipt b z x y q r ∧
      C.active z y ∧ C.height y ≤ C.height x ∧ a.physical + C.reserve z y ≤ C.reserve z x +
        2*fee*stageWeight E.data.M u z ⟨q,r,0⟩ := by
  obtain ⟨v,p,q,r,h,k,receipt,on,ht,cost⟩ := rules.raw_search s n active cap flags
  obtain ⟨y,a,run,ok,eq,norm⟩ := s.align k
  obtain ⟨on',ht',cost'⟩ := rules.align_cost k on (by omega) run
  refine ⟨y,_,q,r,.go h run,ok,receipt.align eq norm,on',ht'.trans ht,?_⟩
  have := Nat.mul_le_mul_left fee (stageWeight_least E.data.M u z ⟨q,r,0⟩)
  rw [Clock.add_physical,Nat.mul_assoc 2]
  simp only [searchClock,Clock.add_physical,Clock.fields,Clock.call,Nat.zero_add]
  omega

end FastLDMI.Numeric.Dynamic.Rules
