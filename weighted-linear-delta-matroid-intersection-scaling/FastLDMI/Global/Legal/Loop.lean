import FastLDMI.Global.Legal.Prefix

/-! # Finite stage loop with heights bounded at every prefix -/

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

/-- The log describes a finite real run, not an upper bound on a
hypothetical number of stages. -/
def LoopPaid (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (C : Dynamic.Cache t m X) (u fee : ℕ) (w : Window) (x : Node t m X) :=
  ∃ y r a es, E.Book A b w x y r a es ∧
    (∀ P, r = Route.special P → C.picked y P) ∧ C.active w.zone y ∧
    C.height y ≤ E.peak ∧ C.height y ≤ C.height x + 2*(bill es).spent ∧
    a.physical + C.reserve w.zone y ≤ C.reserve w.zone x + 7*fee*stages E.data.M u w.zone es

include s ops

theorem Access.loop {h : ℕ} (start : E.Active A b w base x q)
    (cap : E.Safe A b w base h) (on : C.active w.zone x)
    (below : C.height x ≤ h + 2*q.spent) :
    E.LoopPaid A b C u fee w x := by
  obtain ⟨d,ok⟩ := start.valid.valid.feasible
  let fuel (x : Node t m X) (q : Bill) := E.limit base b d - q.spent + (E.live x).card
  suffices go : ∀ k, ∀ x q, E.Active A b w base x q → C.active w.zone x →
      C.height x ≤ h + 2*q.spent → fuel x q < k →
      E.LoopPaid A b C u fee w x from
    go _ x q start on below (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x q act on height bad; omega
  | succ k ih =>
    intro x q act on height remaining
    have fit := height.trans (cap act)
    obtain ⟨v,r,a,e,step,n,p,choice,active,h₀,cost⟩ := ops.stage s act.current on fit
    by_cases endNow : r ≠ .again
    · have z : C.height v ≤ C.height x := by simpa [expense,endNow] using h₀
      refine ⟨v,r,_,_,.stop act.current step n p endNow,choice,active,z.trans fit,
        z.trans (Nat.le_add_right ..),?_⟩
      simpa [stages,Clock.fields] using cost

    have eq := Classical.byContradiction endNow
    subst r
    have next := act.next n p
    have room := ongoing s next ok
    have le := card_le_card p.live
    have decrease : fuel v (q.add e.bill) < k := by
      unfold fuel at remaining ⊢
      rw [Bill.add_spent] at room ⊢
      rcases p.progress rfl with consumed|moved
      · omega
      · have rise := Nat.mul_pos next.current.pos moved
        rw [← p.paid] at rise
        have : 0 < e.bill.spent := by unfold Bill.spent; omega
        omega
    have b := Dynamic.Rules.expense_le p
    have hv : C.height v ≤ h + 2*(q.add e.bill).spent := by rw [Bill.add_spent]; omega
    obtain ⟨y,r,c,es,tail,take,ready,hi,drop,k₀⟩ := ih v _ next active hv decrease
    refine ⟨y,r,_,_,.next act.current step p tail,take,ready,hi,?_,?_⟩
    · rw [bill,Bill.add_spent]
      omega
    unfold stages at *
    simp only [Clock.add_physical,Clock.fields,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

end
end FastLDMI.Numeric.Dispatch.Engine
