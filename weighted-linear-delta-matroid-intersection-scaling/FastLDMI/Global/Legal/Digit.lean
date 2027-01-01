import FastLDMI.Global.Legal.Total
import FastLDMI.Numeric

/-! # A complete digit with released-cache guarantee -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

variable (s : E.Dimensions) (ops : E.Access A b C u fee)

include s ops in
theorem Access.record (ok : E.Good x A b) (fresh : C.clear x) (zero : C.height x = 0)
    (cmp : E.Comparator A b x) :
    ∃ y a ps, E.Record A b x y a ps ∧ C.clear y ∧
      a.physical ≤ 7*fee*whole E.n E.data.M u ps := by
  obtain ⟨v,a,run,n,eq,norm,out,ht,k⟩ := ops.clear_align ok fresh (by omega)
  have l : E.snap v = E.snap x := by
    rw [snap,snap,eq]
    exact Face.snap_eq norm.kept.equiv
  obtain ⟨y,c,ps,j,clear,k₀⟩ := ops.rounds s n out (s.initial cmp l (by omega))
  refine ⟨_,_,_,.go run l j,clear,?_⟩
  rw [Clock.add_physical,whole,Nat.mul_add,Nat.mul_add,Nat.mul_assoc 7 fee E.n]
  omega

theorem Access.solve (s : E.Dimensions) (service : E.Access A b C u (α*E.n*E.data.M))
    (ok : E.Good x A b) (fresh : C.clear x) (zero : C.height x = 0)
    (reset : E.Reset x) (rate : Rate E.data.M E.Q u f)
    (cmp : E.Comparator A b x) :
    ∃ y a, E.Digit x y a ∧ E.FinishedDigit A b y ∧ C.clear y ∧
      a.total ≤ digitCost E.n E.data.M f (7*α) := by
  obtain ⟨y,a,ps,h,out,cost⟩ := service.record s ok fresh zero cmp
  obtain ⟨marks,opt⟩ := h.finalDims s reset
  have v := h.boundDims s rate cmp
  have u := h.basic_boundDims s rate cmp
  have k := cost.trans (Nat.mul_le_mul_left _ v)
  refine ⟨_,_,h.digit,⟨h.last.1,h.last.2,marks,opt⟩,out,?_⟩
  unfold Clock.total digitCost
  refine (Nat.add_le_add u ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.mul_le_mul_left 2 k))).trans_eq ?_
  ring

end
end FastLDMI.Numeric.Dispatch.Engine
