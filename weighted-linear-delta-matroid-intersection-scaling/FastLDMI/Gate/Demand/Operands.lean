import FastLDMI.Execution.Listing.DemandRecord

/-! # Membership of an actual solve argument in a demand script -/
open LDMI.Check
namespace FastLDMI.Gate.Demand
open Global Numeric Listing Subcalls
noncomputable section
set_option maxHeartbeats 300000

variable {A U V X I : Type} {n : ℕ}
variable {P : V → Prop} {k l : Script (Listing.Demand.Arg A U V X)}

def Good (P : V → Prop) (l : Script (Listing.Demand.Arg A U V X)) :=
  ∀ v, Command.feed (Listing.Demand.Arg.solve v) ∈ l → P v

theorem append_good (p : Good P k) (q : Good P l) : Good P (k ++ l) := by
  intro v e
  rcases List.mem_append.mp e with h | h
  · exact p v h
  exact q v h

theorem basic_good (P : V → Prop) (b : List Steps.Event) :
    Good P (basic b : Script (Listing.Demand.Arg A U V X)) := by
  intro v e
  obtain ⟨u,_,a⟩ := List.mem_map.mp e
  cases a

theorem numeric_good {B : Type} (P : V → Prop) (b : Steps.Evaluation B) :
    Good P (numeric b : Script (Listing.Demand.Arg A U V X)) := basic_good P _

theorem response_good (w : Session A U V X) (x : Session.Input A)
    {v : V} (h : P v) : Good P (Listing.Demand.response w x v) := by
  intro y e
  simp [Listing.Demand.response,Listing.Demand.inner,basic,input] at e
  exact e.symm ▸ h

theorem one_good (h : Good P l) (d : Data (Fin n) I) (q : Cap) (g : ℕ) :
    Good P (Listing.Demand.one d q g l) :=
  append_good
    (append_good (append_good (append_good (basic_good P _) (numeric_good P _)) (basic_good P _)) h)
    (append_good (append_good (basic_good P _) (numeric_good P _)) (basic_good P _))

theorem more_good (a : Good P k) (b : Good P l) (d : Data (Fin n) I) (q : Cap) (g : ℕ) :
    Good P (Listing.Demand.one d q g k ++ Listing.Demand.failOps d q g ++ l) :=
  append_good (append_good (one_good a d q g) (append_good (numeric_good P _) (basic_good P _))) b

theorem finished_good (h : Good P l) :
    Good P (Listing.Demand.startOps ++ l ++ Listing.Demand.successOps) :=
  append_good (append_good (basic_good P _) h) (basic_good P _)

end
end FastLDMI.Gate.Demand
