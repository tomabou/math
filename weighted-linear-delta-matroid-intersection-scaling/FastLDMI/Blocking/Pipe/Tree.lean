import FastLDMI.Blocking.Pipe.Coverage

/-! The speculative suffix traversal produces a binary tree and a
provisional color. Only the visited pivot indices are recorded. -/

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

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]


inductive Tree (I : Type) where
  | leaf
  | fork (k : I) (left right : Tree I)

def Tree.splits : Tree I → ℕ
  | .leaf => 0
  | .fork _ a b => 1 + a.splits + b.splits

def Tree.visited : Tree I → Finset I
  | .leaf => ∅
  | .fork k a b => insert k (a.visited ∪ b.visited)

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

inductive Search (o : Arms.Dag.Order I) (T H : Finset I) (φ : I → I)
    (B : I → I → K) : Lane I K → Tree I → Finset I → Prop
  | done {b : Lane I K} :
      probe o H b.screen (B b.j) = none →
      Search o T H φ B b .leaf b.Seats
  | fork {b : Lane I K} {k t₁ t₂ U V} :
      probe o H b.screen (B b.j) = some k →
      Search o T H φ B (first T φ B b k) t₁ U →
      Search o T H φ B (second B b k U) t₂ V →
      Search o T H φ B b (.fork k t₁ t₂) (b.Seats ∪ V)

theorem Search.unique (p : Search o T H φ B b₀ t₀ U)
    (q : Search o T H φ B b₀ t₁ V) : t₀ = t₁ ∧ U = V := by
  induction p generalizing t₁ V with
  | done n =>
    cases q with
    | done => exact ⟨rfl,rfl⟩
    | fork e => rw [n] at e;contradiction
  | fork n _ _ ih jh =>
    cases q with
    | done e => rw [n] at e;contradiction
    | fork e p q =>
      obtain rfl := Option.some.inj (n.symm.trans e)
      obtain ⟨rfl,rfl⟩ := ih p
      obtain ⟨rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl⟩

theorem second_seats :
    (second B b₀ k U).Seats =
      (if B b₀.j k = 0 then b₀.l else b₀.r) ∪ U := by
  unfold second
  split <;> rfl

theorem Search.report (p : Search o T H φ B b₀ t₀ U) :
    U = b₀.Seats ∪ cluster T φ t₀.visited := by
  induction p with
  | done => rw [Tree.visited,cluster_empty,union_empty]
  | @fork b k t₁ t₂ V W _ _ _ ih jh =>
    rw [jh,second_seats,ih,first_seats,Tree.visited,cluster_insert,cluster_union]
    ext i
    simp only [Seats,mem_union]
    split <;> grind

theorem Search.includes (p : Search o T H φ B b₀ t₀ U) :
    b₀.Seats ⊆ U := by
  rw [p.report];exact subset_union_left

theorem Search.full (p : Search o T H φ B b₀ t₀ U)
    (a : Valid T H φ b₀) : Full T φ U := by
  rw [p.report];exact a.full.union cluster_full

end Lane
end
end FastLDMI.Blocking.Route.Pipe
