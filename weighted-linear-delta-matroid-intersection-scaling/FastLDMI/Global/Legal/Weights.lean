import FastLDMI.Global.Legal.Period

/-! # Local cost bounds under dimension hypotheses alone -/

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

theorem Dimensions.tick_bound (s : E.Dimensions) : E.tick ≤ 19000*E.n^2 := by
  have := Prog.budget_bound s.positive s.terms s.storage
  have pos := s.positive
  have sq : E.n ≤ E.n^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_left E.n pos
  unfold tick
  omega

theorem Record.basicDims (h : E.Record A b x y a ps) (s : E.Dimensions) :
    a.basic ≤ (cycles ps + 1) * (190000*E.n^2) := by
  have b : 10*E.tick ≤ 190000*E.n^2 := by have := s.tick_bound; omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ b)
  cases h with
  | go align _ j =>
    have := align.basic
    have := j.basic
    rw [Clock.add_basic,Nat.add_mul,Nat.one_mul]
    omega

theorem Book.upperDims (s : E.Dimensions) (h : E.Book A b w x y r a es)
    (top : w.zone.high = true) (factor : ℕ)
    (cap : (bill es).spent ≤ budget E.n (quota E.n)) :
    stages E.data.M factor w.zone es ≤
      27*(2*(bill es).spent + (5+4*Upper.levels E.n)*E.n) := by
  have d := h.top_data top
  let rs := es.map Event.report
  let p : Period E.data := ⟨rs,bits (rs.length+1),
    Nat.le_of_lt (Nat.lt_log2_self (n:=rs.length+1)),d.traces,
    (E.live x).card,(bill es).rent,d.survive⟩
  have initial : (E.live x).card ≤ E.n :=
    (card_le_univ _).trans (by simpa using s.terms)
  have info : Upper.Inside E.n (bill es) p := ⟨initial,d.high,le_rfl,d.flips⟩
  have charge := info.account s.positive s.square cap
  rw [upper_stages top]
  exact (upper_report (Upper.tighten p)).trans (Nat.mul_le_mul_left _ charge)

theorem Fact.lowDims (s : E.Dimensions) (cur : E.Current A b w x) (n : E.Normal y A b)
    (p : E.Fact b w x y r e) (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    w.zone.1 * stageWeight E.data.M u w.zone e ≤
      300000*f*E.n + w.zone.1*(3*e.bill.spent) := by
  rw [stageWeight,if_neg (by simp [low])]
  apply lower_one cost s.square (cur.tail_size low) (cur.cap_eq low)
  by_cases done : r ≠ .again
  · rw [(p.closing done).1,Nat.mul_zero]
    exact Nat.zero_le _
  have eq := Classical.byContradiction done
  subst r
  rw [p.paid]
  exact Nat.mul_le_mul_right _ (cur.next n p).inside.2.1

theorem Book.low_auxDims (s : E.Dimensions) (h : E.Book A b w x y r a es)
    (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    w.zone.1 * stages E.data.M u w.zone es ≤
      es.length*(300000*f*E.n) + w.zone.1*(3*(bill es).spent) := by
  induction h with
  | stop cur _ n p _ =>
    simpa [stages,bill,Bill.add_spent,show Bill.zero.spent = 0 by rfl] using
      p.lowDims s cur n low cost
  | next cur _ p tail ih =>
    have k := p.lowDims s cur tail.start.normal low cost
    unfold stages at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,bill,Bill.add_spent,
      Nat.add_mul,Nat.one_mul,Nat.mul_add] at k ih ⊢
    omega

theorem Book.lowerDims (s : E.Dimensions) (h : E.Book A b w x y r a es)
    (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    stages E.data.M u w.zone es ≤ 4200003*f*(E.n + (bill es).spent) := by
  have k := h.count low
  have l : (bill es).rent ≤ (bill es).spent := by unfold Bill.spent; omega
  have big : (bill es).spent ≤ f*(bill es).spent := by
    simpa using Nat.mul_le_mul_right (bill es).spent cost.pos
  apply Nat.le_of_mul_le_mul_left _ h.start.floor_pos
  calc
    _ ≤ es.length*(300000*f*E.n) + w.zone.1*(3*(bill es).spent) := h.low_auxDims s low cost
    _ = 300000*f*(E.n*es.length) + w.zone.1*(3*(bill es).spent) := by ring
    _ ≤ 300000*f*(w.zone.1*(14*E.n + (bill es).spent)) + w.zone.1*(3*(bill es).spent) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (k.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_left l _)))) _
    _ ≤ 300000*f*(w.zone.1*(14*E.n + 14*(bill es).spent)) +
        w.zone.1*(3*(f*(E.n + (bill es).spent))) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        omega
      · apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add]
        omega
    _ = _ := by ring
end
end FastLDMI.Numeric.Dispatch.Engine
