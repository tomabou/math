import FastLDMI.Numeric.Dispatch.Weights

/-!
# The upper-band bound for the actual dispatcher

Each non-final stage here must have a unit movement. Its price is the
post-search terminal count. Thus the physical reports satisfy exactly
the survival recursion used in the D31 charging theorem.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling

theorem upper_report {T I : Type} {D : Data T I} (p : Period D) :
    D.M*(2*tally Report.units p.xs + p.xs.length + tally Report.calls p.xs) +
      2*tally Report.flips p.xs ≤ 27*p.account := by
  have count := p.count
  have calls := Nat.mul_le_mul_left D.M (tally_calls p.ok)
  have length : D.M*p.xs.length ≤ p.account := by
    rw [Nat.mul_comm]
    unfold Period.account
    omega
  have flips : tally Report.flips p.xs ≤ p.account := by unfold Period.account; omega
  rw [Nat.mul_add,Nat.mul_add,show D.M*(2*tally Report.units p.xs) =
      2*(D.M*tally Report.units p.xs) by ring]
  omega

namespace Engine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {p : Panel}

theorem Current.high (h : E.Current A b w x) (top : w.zone.high = true) :
    E.data.M ≤ (E.live x).card := by
  have m := h.inside.2.2
  rw [top] at m
  simp only [Bool.true_eq_false,false_or] at m
  omega

structure TopData (D : Data (Fin t) I) (k : ℕ) (es : List Event) : Prop where
  survive : Survive k (es.map Event.report) (bill es).rent
  traces : ∀ r ∈ es.map Event.report, ∃ S, Trace D S start r
  high : Upper.High D.M k (es.map Event.report)
  flips : tally Report.flips (es.map Event.report) ≤ (bill es).up + (bill es).down

theorem Book.top_data (h : E.Book A b w x y r a es) (top : w.zone.high = true) :
    TopData E.data (E.live x).card es := by
  induction h with
  | @stop x y r a e active _ _ f done =>
    obtain ⟨tr,k,flips,_⟩ := f.high top
    have paid := f.paid
    rw [(f.closing done).1,Nat.mul_zero] at paid
    refine ⟨?_,?_,?_,?_⟩
    · simp only [bill,Bill.add,Bill.zero,paid,Nat.zero_add,List.map_singleton]
      exact .last _ _ (by omega)
    · simpa using tr
    · exact ⟨active.high top,True.intro⟩
    · simpa [tally,bill,Bill.zero,Bill.add] using flips
  | @next x v y r a c e es active _ f _ ih =>
    obtain ⟨tr,k,flips,unit⟩ := f.high top
    have paid := f.paid
    rw [unit rfl,Nat.mul_one] at paid
    refine ⟨?_,?_,?_,?_⟩
    · simp only [bill,Bill.add,paid,List.map_cons]
      rw [k]
      exact .step _ _ _ ih.survive
    · simp only [List.map_cons,List.forall_mem_cons]
      exact ⟨tr,ih.traces⟩
    · simp only [List.map_cons,Upper.High]
      refine ⟨active.high top,?_⟩
      rw [k,Nat.add_sub_cancel_left]
      exact ih.high
    · have := ih.flips
      simp only [bill,Bill.add,List.map_cons,tally_cons]
      omega

theorem Book.upper (s : E.System A b) (h : E.Book A b w x y r a es)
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

end Engine
end FastLDMI.Numeric.Dispatch
