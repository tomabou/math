import FastLDMI.Numeric.Dispatch.Volume

/-!
# Composition with physical running times

This interface is for amortized bounds on the actual physical calls.
A physical analysis can replace the proof annotation on a given stage
by its own report, provided it proves all the stage facts for it. Neither
the execution, its output nor its time is changed. This accommodates
different successful traces at a fixed price.

The numerical clock and all combinatorial sums have already been bounded
without these hypotheses. The payment assumptions here are necessary
only for a bound on the other component of the clock.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x₀ x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {p : Panel} {ps : List Panel} {u f fee : ℕ}

/-- A bound for M times the largest cumulative length of large nodes.
Only the proof reads it. The bound applies at the beginning and end
of each actual stage, even across a restart. -/
def peak (E : Engine t m I K X) := 2 * budget E.n (Scaling.quota E.n)

theorem System.peak_bound (s : E.System A b) {H : ℕ} (ok : E.data.M * H ≤ E.peak) :
    H ≤ 2048*(Scaling.quota E.n+1)*E.data.M := by
  have le := Nat.mul_le_mul_left (2048*(Scaling.quota E.n+1)) s.cover
  apply Nat.le_of_mul_le_mul_left _ E.data.large
  unfold peak budget at ok
  exact ok.trans (le_trans (le_of_eq (by ring)) (le.trans (le_of_eq (by ring))))

/-- The fee is the cost per unit in the normalized account, typically
a multiplier times n*M. The reserve belongs to the physical cache.
The height can be taken to be zero once the upper range is left. -/
structure Payment (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (x₀ : Node t m X) (u fee : ℕ) where
  reserve : Zone → Node t m X → ℕ
  active : Zone → Node t m X → Prop
  fresh : Node t m X → Prop
  height : Node t m X → ℕ
  /-- Information attached to the route selected using the measured sizes. -/
  picked : Node t m X → Mask m → Prop
  initial : ∀ {v c}, E.Align x₀ v c → E.Normal v A b →
    fresh v ∧ height v = 0 ∧ c.physical ≤ fee*E.n
  enter : ∀ {x v c}, E.Normal x A b → fresh x → height x ≤ E.peak →
    0 < (E.live x).card → E.Opening x v c →
    active (E.window x).zone v ∧ height v ≤ height x ∧
      c.physical + reserve (E.window x).zone v ≤ fee*E.n
  stage : ∀ {w x y r c e}, E.Current A b w x → active w.zone x → height x ≤ E.peak →
    E.Stage w x y r c → E.Normal y A b → E.Fact b w x y r e →
    ∃ e', E.Fact b w x y r e' ∧ (∀ P, r = Route.special P → picked y P) ∧ active w.zone y ∧
      height y ≤ height x + 2*e.bill.spent ∧
      c.physical + reserve w.zone y ≤ reserve w.zone x + fee*stageWeight E.data.M u w.zone e'
  finish : ∀ {x v c r z}, E.Normal x A b → active z x → height x ≤ E.peak →
    (∀ P, r = Route.special P → Query E.data x.tree (E.face x) P true none ∧ picked x P) →
    E.Finish r x v c → fresh v ∧ height v ≤ height x ∧ c.physical ≤ reserve z x + fee*E.n

namespace Payment

variable (pay : E.Payment A b x₀ u fee)

theorem book (h : E.Book A b w x y r a es) (start : pay.active w.zone x)
    (room : pay.height x + 2*(bill es).spent ≤ E.peak) :
    ∃ es', E.Book A b w x y r a es' ∧ (∀ P, r = Route.special P → pay.picked y P) ∧ pay.active w.zone y ∧
      pay.height y ≤ pay.height x + 2*(bill es).spent ∧
      a.physical + pay.reserve w.zone y ≤ pay.reserve w.zone x + fee*stages E.data.M u w.zone es' := by
  induction h with
  | stop cur step n p done =>
    obtain ⟨e,f,choice,g,hg,k⟩ := pay.stage cur start (by omega) step n p
    exact ⟨_,.stop cur step n f done,choice,g,by rw [bill,Bill.add_spent]; omega,
      by simpa [stages,Clock.fields] using k⟩
  | next cur step p tail ih =>
    obtain ⟨e,f,_,g,hg,k⟩ := pay.stage cur start (by omega) step tail.start.normal p
    rw [bill,Bill.add_spent] at room ⊢
    obtain ⟨es,b,choice,i,hi,l⟩ := ih g (by omega)
    refine ⟨_,.next cur step f b,choice,i,by omega,?_⟩
    unfold stages at *
    simp only [Clock.add_physical,Clock.fields,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem segment (h : E.Segment A b x y a p) (ready : pay.fresh x)
    (room : pay.height x + 2*p.charge.spent ≤ E.peak) :
    ∃ p', E.Segment A b x y a p' ∧ pay.fresh y ∧
      pay.height y ≤ pay.height x + 2*p.charge.spent ∧
      a.physical ≤ 2*fee*weight E.n E.data.M u p' := by
  cases h with
  | run start pos enter silent live tree act fixed watch book finish n out =>
    simp only [Bill.add_spent] at room ⊢
    obtain ⟨on,h₀,l⟩ := pay.enter start ready (by omega) pos enter
    obtain ⟨es,book',choice,i,h₁,k⟩ := pay.book book on (by omega)
    obtain ⟨ok,h₂,endCost⟩ := pay.finish book.endstate i (by omega) (by
      intro P eq
      refine ⟨?_,choice P eq⟩
      rcases book.finished with ⟨cut,_⟩ | ⟨Q,special,q⟩
      · rw [cut] at eq; cases eq
      · rw [special] at eq; cases eq; exact q) finish
    refine ⟨_,.run start pos enter silent live tree act fixed watch book' finish n out,ok,by omega,?_⟩
    simp only [Clock.add_physical,weight,Nat.mul_assoc 2,Nat.mul_add]
    omega

theorem journey (h : E.Journey A b x y a ps) (ready : pay.fresh x)
    (room : pay.height x + 2*spend ps ≤ E.peak) :
    ∃ ps', E.Journey A b x y a ps' ∧ pay.fresh y ∧ pay.height y ≤ E.peak ∧
      a.physical ≤ 2*fee*(ps'.map (weight E.n E.data.M u)).sum := by
  induction h with
  | done x n empty =>
    exact ⟨_,.done x n empty,ready,by omega,by simp [checks,Clock.value,Clock.fields]⟩
  | more step _ ih =>
    rw [spend_cons] at room
    obtain ⟨p,h,g,hg,k⟩ := pay.segment step ready (by omega)
    obtain ⟨ps,j,i,hi,l⟩ := ih g (by omega)
    refine ⟨_,.more h j,i,hi,?_⟩
    simp only [checks,Clock.add_physical,Clock.fields,Clock.value,List.map_cons,
      List.sum_cons,Nat.mul_add]
    omega

include pay

theorem record (h : E.Record A b x₀ y a ps) (s : E.System A b) (cmp : E.Comparator A b x₀) :
    ∃ ps', E.Record A b x₀ y a ps' ∧ pay.fresh y ∧ pay.height y ≤ E.peak ∧
      a.physical ≤ 2*fee*whole E.n E.data.M u ps' := by
  have cap : 2*spend ps ≤ E.peak := Nat.mul_le_mul_left _ (h.spent s cmp)
  cases h with
  | go align eq j =>
    have ok : ∀ {v c ps}, E.Journey A b v y c ps → E.Normal v A b := by
      intro v c ps z
      cases z with
      | done _ n => exact n
      | more h => exact h.old
    obtain ⟨g,h₀,k⟩ := pay.initial align (ok j)
    obtain ⟨ps,j',fresh,hi,l⟩ := pay.journey j g (by rw [h₀,Nat.zero_add]; exact cap)
    refine ⟨_,.go align eq j',fresh,hi,?_⟩
    rw [Clock.add_physical,whole,Nat.mul_add,Nat.mul_add,Nat.mul_assoc 2 fee E.n]
    omega

theorem physical (s : E.System A b) (h : E.Record A b x₀ y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x₀) :
    a.physical ≤ 2*fee*(volume E.n f * E.n) := by
  obtain ⟨ps',h',_,_,k⟩ := pay.record h s cmp
  exact k.trans (Nat.mul_le_mul_left _ (h'.bound s rate cmp))

end Payment

def digitCost (n M f α : ℕ) := (190000+2*α)*volume n f*n^2*M

theorem Record.clock (s : E.System A b) (h : E.Record A b x y a ps)
    (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x)
    {α : ℕ} (pay : E.Payment A b x u (α*E.n*E.data.M)) :
    a.total ≤ digitCost E.n E.data.M f α := by
  unfold Clock.total
  refine (Nat.add_le_add (h.basic_bound s rate cmp) (pay.physical s h rate cmp)).trans ?_
  unfold digitCost
  exact le_of_eq (by ring)

end FastLDMI.Numeric.Dispatch.Engine
