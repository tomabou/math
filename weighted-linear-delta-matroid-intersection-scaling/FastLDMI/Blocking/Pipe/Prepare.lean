import FastLDMI.Blocking.Pipe.Blend

/-! On a rank-one boundary, test the actual residual, including all prefix coordinates, before invoking DFS. A zero residual produces no ordinary read. -/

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
omit [Fintype I]

def Machine.delta (c : Machine I X) (s : Tape X I K Y) (a b : X) :=
  reduce c.row c.H (s.book.val a) (s.book.val b)

def Machine.load (c : Machine I X) (s : Tape X I K Y) (a b e : X) (μ : List X) :=
  let t := s.write e μ (c.delta s a b) true
  if slope c.row c.H (s.book.val a) (s.book.val b) = 0 then t.attach e b ∅ else t

inductive Prepare (c : Machine I X) (L : Finset I) (step : Deck.Child X Y I K)
    (s : Tape X I K Y) (a b : X) :
    Tape X I K Y → Option (Plan I K) → Finset I → Lane.Tree I → Prop
  | stop : spot c.row L (c.delta s a b) = none →
      Prepare c L step s a b (s.attach a b ∅) none ∅ .leaf
  | lift {e μ u p R t} :
      spot c.row L (c.delta s a b) ≠ none →
      s.spare = e :: μ →
      Submit c L step (c.load s a b e μ) none a e u p R t →
      Prepare c L step s a b (u.blend a b e p) p R t

theorem Machine.delta_eq (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y) :
    c.delta s₀ a₁ a₂ = reduce c.row c.H x y := by rw [delta,l.2,r.2]

theorem Ready.load (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (f : Flat c.H x y) (q : First c.row c.H x y)
    (v : spot c.row L (c.delta s₀ a₁ a₂) ≠ none) (n : s₀.spare = e :: μ) :
    Ready A S L c okay (c.load s₀ a₁ a₂ e μ) ∧
    Stage s₀ (c.load s₀ a₁ a₂ e μ) 1 ∧
    e ∈ (c.load s₀ a₁ a₂ e μ).listed ∧
    Names (c.load s₀ a₁ a₂ e μ).book e (reduce c.row c.H x y) := by
  have b : Blank c.H (c.delta s₀ a₁ a₂) := by
    rw [Machine.delta_eq l r]
    exact slope_ok f q
  obtain ⟨a,z⟩ := u.write (flag:=true) n (spot_lit v) (fun _ => b)
  have m : Names (s₀.write e μ (c.delta s₀ a₁ a₂) true).book e
      (reduce c.row c.H x y) := by
    rw [←Machine.delta_eq (c:=c) l r]
    exact new_name
  simp only [Machine.load,l.2,r.2]
  split
  · next h =>
    have g : Names (s₀.write e μ (c.delta s₀ a₁ a₂) true).book e y := by
      simpa [reduce,h] using m
    obtain ⟨d,f⟩ := a.attach g (z.names r)
      (Bound.simple (u.valid.line r) (Along.refl ..))
    exact ⟨d,z.chain f,mem_insert_self _ _,f.names m⟩
  exact ⟨a,z,mem_insert_self _ _,m⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
