import FastLDMI.Blocking.Pipe.LeafCost

/-! Minima of provisional seats are already represented in the caller's account. -/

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
omit [Fintype I]

def Marked (c : Machine I X) (F : Finset X) (U : Finset I) :=
  ∀ i, Minimal U i → c.ord i ∈ F

theorem Marked.empty : Marked c F ∅ :=
  fun _ n => (notMem_empty _ n.1).elim

theorem Marked.union (l : Marked c F U) (r : Marked c F V) :
    Marked c F (U ∪ V) := by
  intro i m
  rcases mem_union.mp m.1 with n|n
  · exact l _ ⟨n,fun _ t => m.2 _ (mem_union_left _ t)⟩
  exact r _ ⟨n,fun _ t => m.2 _ (mem_union_right _ t)⟩

theorem Marked.of_min (u : Minimal U i) (v : c.ord i ∈ F) : Marked c F U := by
  intro j m
  rw [le_antisymm (m.2 _ u.1) (u.2 _ m.1)]
  exact v

theorem Marked.of_fiber (g : Scheme T c.H φ A) (n : k ∈ c.H)
    (v : c.ord (φ k) ∈ F) : Marked c F (fiber T φ k) :=
  .of_min (g.root (g.later n)) v

theorem Rich.cluster (g : Scheme T c.H φ A)
    (u : Rich c φ s₀ F R) (p : V ⊆ R) (q : V ⊆ c.H) :
    Marked c F (cluster T φ V) := by
  intro i m
  obtain ⟨j,t,e⟩ := mem_image.mp (in_cluster.mp m.1).2
  rw [←m.fixed g cluster_full,←e]
  exact (u.cover j (p t) (q t)).2

theorem Visit.retired (v : Visit A S L c step φ ψ s₀ j₀ p₀)
    (h : p₀.reply = .loss W) : j₀.tree.visited ⊆ p₀.paid := by
  cases v <;> exact Notice.lost h

end Memo
end
end FastLDMI.Blocking.Route.Pipe
