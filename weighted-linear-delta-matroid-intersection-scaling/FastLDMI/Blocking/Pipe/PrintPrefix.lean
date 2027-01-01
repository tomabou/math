import FastLDMI.Blocking.Pipe.Print

/-! Every nonempty message prefix has a certified terminal run with exactly its requested columns. Unprinted subtrees use no tickets. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

theorem Print.before {μ : O → Option I} (h : Print p μ s ys n t m)
    (e : zs <+: ys) (q : zs ≠ []) :
    ∃ a, Row p s [] zs true a ∧ a.columns = demands μ zs ∧
      a.full = 0 ∧ a.ticks ≤ n+3*zs.length := by
  induction h generalizing zs with
  | stop => simp at e;contradiction
  | @mark s t r y ys n m v h ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨rfl,l⟩ := List.cons_prefix_cons.mp e
      by_cases b : zs = []
      · subst zs
        refine ⟨_,.hit v rfl,?_,rfl,?_⟩
        · simp [ink_columns]
        simp [Pulse.bill]
      obtain ⟨a,h,c,f,d⟩ := ih l b
      refine ⟨_,.give v h,?_,?_,?_⟩
      · rw [ink_columns];exact congrArg (_ ∪ ·) c
      · simp [Bill.join,Pulse.bill,ink,f]
      simp only [Bill.join,Pulse.bill,List.length_cons]
      omega
  | unwind v _ ih =>
    obtain ⟨a,h,c,f,d⟩ := ih e q
    refine ⟨_,.give v h,?_,?_,?_⟩
    · simp [Bill.join,Pulse.bill,pause,c]
    · simp [Bill.join,Pulse.bill,pause,f]
    simp only [Bill.join,Pulse.bill]
    omega

end FastLDMI.Blocking.Route.Pipe.Spool
