import FastLDMI.Blocking.Pipe.TransitSeal

/-! Completing the ledger at an interior job, including the returned residual. -/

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
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

def Through (c : Machine I X) (T : Finset I) (F : Finset X) (courier : Courier step)
    (s : Tape X I K Y) (j : Job I X K) (p : Notice X I K Y) :=
  Transit c T F courier s p.next (p.visits + part j.tree p.paid)

theorem ActiveJob.close (h : Access c (L \ S) F) (u : Ready A S L c okay s₀)
    (j : Admitted A S L c φ s₀ j₀) (v : ActiveJob c (L \ S) φ s₀ j₀ F R)
    (p : Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) n₀ p₀)
    (s : Transit c (L \ S) F courier s₀ p₀.next n₁)
    (l : n₁ ≤ p₀.visits + part j₀.tree (j₀.seal S L c ψ p₀).paid) :
    Through c (L \ S) F courier s₀ j₀ (j₀.seal S L c ψ p₀) :=
  s.seal (p₀:=p₀) p.post (p.growth.progress.sub j.name.1)
    (p.growth.progress.sub (j.peer u).1) v.left (h.includes v.right) l

theorem Transit.recover (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length)
    (j : Admitted A S L c φ s₀ j₀) (v : ActiveJob c (L \ S) φ s₀ j₀ F R)
    (p : Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) n₀ p₀)
    (s : Transit c (L \ S) F courier s₀ p₀.next n₁)
    (t : Persists (j₀.load A s₀ k).book p₀.next.book) :
    Transit c (L \ S) F courier s₀ (j₀.returnName A s₀ k p₀).next n₁ := by
  unfold Job.returnName
  split
  · exact s
  next e =>
    have a : s₀.spare.headD j₀.name ∈ p₀.next.book.used := by
      apply t.sub
      rw [Job.load,if_neg e]
      exact mem_insert_self ..
    exact s.confirm (p₀:=p₀) p.post a (p.growth.progress.sub j.name.1)
      (Eligible.fresh u (u.head n)) v.left

theorem Job.sameVisits :
    (j₀.returnName A s₀ k p₀).visits = p₀.visits := by
  unfold returnName
  split <;> rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
