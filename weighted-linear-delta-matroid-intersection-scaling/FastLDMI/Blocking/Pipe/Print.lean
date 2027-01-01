import FastLDMI.Blocking.Pipe.Ride

/-! Output-only fragments with a prescribed column request for each message. Two tickets per emitted record suffice for stack unwinding between messages. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

def demands (μ : O → Option I) (ys : List O) := (ys.filterMap μ).toFinset

@[simp] theorem demands_nil (μ : O → Option I) : demands μ [] = ∅ := rfl

theorem demands_append (μ : O → Option I) (ys zs : List O) :
    demands μ (ys++zs) = demands μ ys ∪ demands μ zs := by
  simp [demands]

def ink (μ : O → Option I) (y : O) : Pulse I O := ⟨some y,μ y,false⟩
def pause : Pulse I O := ⟨none,none,false⟩

theorem ink_columns (μ : O → Option I) (y : O) (ys : List O) :
    demands μ (y::ys) = (ink μ y).bill.columns ∪ demands μ ys := by
  simp only [demands,List.filterMap_cons,Pulse.bill,ink]
  cases μ y <;> simp

inductive Print (p : Driver I A O S) (μ : O → Option I) :
    S → List O → ℕ → S → ℕ → Prop where
  | stop {s n} : Print p μ s [] n s n
  | mark {s t r y ys n m} :
      p s = .give (ink μ y) t →
      Print p μ t ys (n+2) r m → Print p μ s (y::ys) n r m
  | unwind {s t r ys n m} :
      p s = .give pause t → Print p μ t ys n r m → Print p μ s ys (n+1) r m

variable {μ : O → Option I}
theorem Print.concat (h : Print p μ s ys n t m) (g : Print p μ t zs m r u) :
    Print p μ s (ys++zs) n r u := by
  induction h with
  | stop => exact g
  | mark e _ ih => exact .mark e (ih g)
  | unwind e _ ih => exact .unwind e (ih g)

theorem Print.scatter (h : Print p μ s ys n t m) :
    ∃ a, Ride p s [] ys t a ∧ a.columns = demands μ ys ∧
      a.full = 0 ∧ a.ticks + m ≤ n+3*ys.length := by
  induction h with
  | stop => exact ⟨_,.stay,rfl,rfl,by simp [Bill.empty]⟩
  | mark e _ ih =>
    obtain ⟨a,h,c,f,d⟩ := ih
    refine ⟨_,.give e h,?_,?_,?_⟩
    · rw [ink_columns];exact congrArg (_ ∪ ·) c
    · simp [Bill.join,Pulse.bill,pause,ink,f]
    simp only [Bill.join,Pulse.bill,List.length_cons];omega
  | unwind e _ ih =>
    obtain ⟨a,h,c,f,d⟩ := ih
    refine ⟨_,.give e h,?_,?_,?_⟩
    · simp [Bill.join,Pulse.bill,pause,c]
    · simp [Bill.join,Pulse.bill,pause,ink,f]
    simp only [Bill.join,Pulse.bill];omega

end FastLDMI.Blocking.Route.Pipe.Spool
