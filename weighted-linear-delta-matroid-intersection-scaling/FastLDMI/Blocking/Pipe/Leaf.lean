import FastLDMI.Blocking.Pipe.Played

/-! A suppressed endpoint can vanish. If it does not, the flat comparison uses the transient name, then restores all the suppressed coordinates in one operation. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}

def Job.test (j : Job I X K) (c : Machine I X) (L : Finset I) :=
  spot c.row L j.lane.screen

def Job.empty (j : Job I X K) (s : Tape X I K Y) : Notice X I K Y :=
  ⟨s,.loss j.right,∅,0⟩

def Job.wipe (j : Job I X K) (s : Tape X I K Y) (e : X) (μ : List X) :=
  s.write e μ j.lane.screen false

def Job.returned (j : Job I X K) (c : Machine I X) (s : Tape X I K Y)
    (p : Option (Plan I K)) (R : Finset I) (t : Lane.Tree I) : Notice X I K Y :=
  ⟨s,unmask j.right (response s.book (j.peer c) p),R,t.splits⟩

theorem Admitted.empty (u : Ready A S L c okay s₀)
    (j : Admitted A S L c φ s₀ j₀) (z : j₀.test c L = none) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) 0 (j₀.empty s₀) := by
  have f : Blank L j₀.lane.screen := spot_none.mp z
  obtain ⟨p,d,_,q⟩ := j.align.ry
  refine ⟨u,.refl,⟨empty_subset _,p,d,⟨0,?_⟩,q⟩,Roof.empty⟩
  intro i n
  have e := f i (mem_sdiff.mp n).1
  have l : i ∉ j₀.lane.r := fun m => (mem_sdiff.mp n).2 (j.align.right m)
  simpa only [zero_mul,Lane.screen,erase,if_neg l] using e

theorem Admitted.wipe (u : Ready A S L c okay s₀)
    (j : Admitted A S L c φ s₀ j₀) (z : j₀.test c L ≠ none)
    (n : s₀.spare = e :: μ) :
    Ready A S L c okay (j₀.wipe s₀ e μ) ∧ Stage s₀ (j₀.wipe s₀ e μ) 1 ∧
    Names (j₀.wipe s₀ e μ).book e j₀.lane.screen := by
  obtain ⟨a,t⟩ := u.write (flag:=false) n (spot_lit z) (by simp)
  exact ⟨a,t,new_name⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
