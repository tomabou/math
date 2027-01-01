import FastLDMI.Numeric.Dynamic.Payment

/-! # Primitive operations on their actual domains -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

structure Dimensions (E : Engine t m I K X) : Prop where
  four : E.data.charge = 4
  layout : Layout E.data
  positive : 0 < E.n
  terms : t ≤ E.n
  storage : m ≤ 2*E.n
  pairs : Fintype.card I ≤ E.n
  cover : E.n ≤ E.data.M^2
  square : E.data.M^2 ≤ 4*E.n

/-- Each clause combines progress, the returned value and the time estimate
on one execution. Calls need to be defined only on the states reachable
in the indicated phase with its cache invariant and height bound. -/
structure Access (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (C : Dynamic.Cache t m X) (u fee : ℕ) : Prop where
  det : Numeric.Deterministic E.op
  reset : ∀ {x}, E.Normal x A b → C.clear x → C.height x ≤ E.peak → 0 < (E.live x).card →
    ∃ v p, E.call x .reset v p ∧
    E.views.ok x.tree v ∧ E.views.face v = (E.face x).reset ∧
    C.active (E.window x).zone ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
      p + C.reserve (E.window x).zone ⟨x.tree,v⟩ ≤ fee*E.n
  watch : ∀ {x z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = true → 128*E.data.M < (E.live x).card →
    (∀ i, ((E.face x).marks i).seen = none) →
    ∃ v p, E.call x .watch v p ∧
    E.views.ok x.tree v ∧ E.views.face v = (E.face x).watch univ ∧
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*E.n
  release : ∀ {x z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak →
    ∃ v p, E.call x .release v p ∧
    E.views.ok x.tree v ∧ (E.face x).Open false (E.views.face v) ∧
    C.clear ⟨x.tree,v⟩ ∧ (∀ P, C.picked x P → C.picked ⟨x.tree,v⟩ P) ∧
      C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ C.reserve z x + fee*E.n
  batch : ∀ {x z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = true → 128*E.data.M < (E.live x).card →
    Chart.Seen (E.face x).marks (E.face x).origin →
    ∃ v p, E.call x .batch v p ∧
    E.views.ok x.tree v ∧
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ ∃ r,
      Face.Marked E.data (E.face x) start (E.views.face v) r ∧
      p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*upper E.data.M r
  consume : ∀ {x z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = false →
    ∃ v p, E.call x (.consume z.marked) v p ∧
    E.views.ok x.tree v ∧ (E.face x).Consume z.marked (E.views.face v) ∧
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*(seek E.data.M u z + changed (E.face x).marks (E.views.face v).marks)
  sizes : ∀ {x z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → 0 < (E.live x).card →
    (E.face x).chart.stopped →
    ∃ v p, E.call x .sizes v p ∧
    E.views.ok x.tree v ∧ E.views.face v = E.face x ∧
    x.tree.Light (E.live x) E.data.M (E.views.size v) ∧
    (∀ P, x.tree.Selection (E.live ⟨x.tree,v⟩) E.data.M (E.views.size v) .individual P →
      C.picked ⟨x.tree,v⟩ P) ∧ C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*E.data.M
  prepare : ∀ {x z L}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = false →
    z.cap = some L → 0 < L → (E.face x).chart.stopped →
    ∃ v p, E.call x (.prepare L) v p ∧
    E.views.ok x.tree v ∧ (E.face x).Open true (E.views.face v) ∧
    C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*(E.data.M * root L + changed (E.face x).marks (E.views.face v).marks)
  ask : ∀ {x z P}, E.Good x A b → C.ready z x → C.height x ≤ E.peak → z.high = false →
    Query E.data x.tree (E.face x) P false z.cap →
    ∃ v p, E.call x (Engine.askCommand x P false z.cap) v p ∧
    E.views.ok x.tree v ∧ E.views.face v = E.face x ∧
    x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) (E.views.answer v) ∧
    C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ ∀ i ∈ P, p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*breadth E.data.M u z (E.views.answer v i)
  raise : ∀ {x z P d}, E.Good x A b → C.ready z x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P false z.cap →
    x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) d →
    (z.high = true → z.cap = some 1) →
    ∃ v p, E.call x (Engine.upCommand x P false d) v p ∧
    E.views.ok (x.tree.shorten d) v ∧ E.views.face v = (E.face x).raise (x.tree.prices d) ∧
    C.active z ⟨x.tree.shorten d,v⟩ ∧
      C.height ⟨x.tree.shorten d,v⟩ ≤ C.height x + rise E.data.M z ∧ ∀ i ∈ P,
      p + C.reserve z ⟨x.tree.shorten d,v⟩ ≤ C.reserve z x + fee*breadth E.data.M u z (d i)
  align : ∀ {x z}, E.Good x A b → C.active z x → C.height x ≤ E.peak + 2*E.data.M →
    ∃ v p, E.call x (.align (E.normalize x).out) v p ∧
    E.views.ok (E.normalize x).out v ∧ E.views.face v = E.face x ∧
    C.active z ⟨(E.normalize x).out,v⟩ ∧ C.height ⟨(E.normalize x).out,v⟩ ≤ C.height x ∧
      p + C.reserve z ⟨(E.normalize x).out,v⟩ ≤ C.reserve z x + fee*E.data.M
  individual : ∀ {x P}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P true none → C.picked x P →
    ∃ v p, E.call x (Engine.askCommand x P true none) v p ∧
    E.views.ok x.tree v ∧ E.views.face v = E.face x ∧
    x.tree.Width (E.face x).chart P true (x.tree.limit none (List.finRange m)) (E.views.answer v) ∧
    C.picked ⟨x.tree,v⟩ P ∧ C.clear ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  advance : ∀ {x P d}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P true none → C.picked x P →
    x.tree.Width (E.face x).chart P true (x.tree.limit none (List.finRange m)) d →
    ∃ v p, E.call x (Engine.upCommand x P true d) v p ∧
    E.views.ok (x.tree.shorten d) v ∧ E.views.face v = (E.face x).raise (x.tree.prices d) ∧
    C.clear ⟨x.tree.shorten d,v⟩ ∧ C.height ⟨x.tree.shorten d,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  maximum : ∀ {x}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    ∃ v p, E.call x .maximum v p ∧
    E.views.ok x.tree v ∧ (E.face x).Maximum (E.views.face v) ∧
    C.clear ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  normalize : ∀ {x}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    ∃ v p, E.call x (.align (E.normalize x).out) v p ∧
    E.views.ok (E.normalize x).out v ∧ E.views.face v = E.face x ∧
    C.clear ⟨(E.normalize x).out,v⟩ ∧ C.height ⟨(E.normalize x).out,v⟩ ≤ C.height x ∧ p ≤ fee*E.n

end
end FastLDMI.Numeric.Dispatch.Engine
