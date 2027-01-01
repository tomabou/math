import FastLDMI.Blocking.Pipe.Prepare

/-! Rank-one dispatch uses at most one auxiliary slot. It terminates and is deterministic whenever the earlier service does. -/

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
variable [DecidableEq K]

theorem prepare (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (f : Flat c.H x y) (q : First c.row c.H x y) (m : 0 < s₀.spare.length) :
    ∃ t p R tr, Prepare c L step s₀ a₁ a₂ t p R tr := by
  by_cases v : spot c.row L (c.delta s₀ a₁ a₂) = none
  · exact ⟨_,_,_,_,.stop v⟩
  obtain ⟨e,μ,n⟩ := room m
  obtain ⟨a,_,h,_⟩ := u.load l r f q v n
  obtain ⟨_,_,_,_,j⟩ := submit g a h none a₁
  exact ⟨_,_,_,_,.lift v n j⟩

theorem Prepare.valid (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (f : Flat c.H x y) (q : First c.row c.H x y)
    (p : Prepare c L step s₀ a₁ a₂ s₁ ans R tr) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R 1 := by
  cases p with
  | stop n =>
    rw [Machine.delta_eq l r] at n
    exact (simple u l r (Bound.simple (u.valid.line l) (slope_null n))).widen (by decide)
  | lift v n p =>
    obtain ⟨a,t,h,b⟩ := u.load l r f q v n
    have z := (p.valid g a h (t.names l) b).blend (t.names l) (t.names r) b (slope_ok f q)
    exact ⟨z.post,t.chain z.growth,z.result,z.roof⟩

omit [Fintype I] in
theorem Prepare.unique (u : Deck.Unique step) {ans' : Option (Plan I K)} {tr' : Lane.Tree I}
    (p : Prepare c L step s₀ a₁ a₂ s₁ ans R tr)
    (q : Prepare c L step s₀ a₁ a₂ s₂ ans' V tr') :
    s₁ = s₂ ∧ ans = ans' ∧ R = V ∧ tr = tr' := by
  cases p with
  | stop m =>
    cases q with
    | stop => exact ⟨rfl,rfl,rfl,rfl⟩
    | lift n => exact (n m).elim
  | lift n e a =>
    cases q with
    | stop m => exact (n m).elim
    | lift _ f b =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (e.symm.trans f)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique u b
      exact ⟨rfl,rfl,rfl,rfl⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
