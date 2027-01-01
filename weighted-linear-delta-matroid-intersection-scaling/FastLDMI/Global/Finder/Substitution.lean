import FastLDMI.Arms.Offers

/-! # Recovering exact flags after one layer of virtual choices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]

variable {X R : Type} {D A B L : G → Type}
    {test : X → R → Prop} {offer : Finset V → X → Prop}
    {tests : ∀ i, A i → B i → Prop} {offers : Offers D A}
    {pass : R → (∀ i, A i) → Prop}
    {P : Finset V → ∀ i, Finset (D i)}
    {F : Flags D A L} {f : Flag V X J} {choose : J → ∀ i, L i}

/-- The only facts about the underlying representation required at a join.
Each successful test at the parent is a simultaneous choice in its children.
The same support cannot give two projectively different answers. -/
structure Decomposition (test : X → R → Prop) (offer : Finset V → X → Prop)
    (tests : ∀ i, A i → B i → Prop) (offers : Offers D A)
    (pass : R → (∀ i, A i) → Prop) (P : Finset V → ∀ i, Finset (D i)) : Prop where
  context : ∀ r, Context tests (pass r)
  same : ∀ d x y, offer d x → offer d y → ∀ r, test x r ↔ test y r
  rule : ∀ d r, (∃ x, offer d x ∧ test x r) ↔ Arms.Real offers (pass r) (P d)
  mono : ∀ {d e}, d ⊆ e → ∀ i, P d i ⊆ P e i
  inj : Function.Injective P

/-- The certificate to be provided by any local ordered response algorithm.
It refers only to the virtual child labels. -/
structure Solution (test : X → R → Prop) (pass : R → (∀ i, A i) → Prop)
    (F : Flags D A L) (f : Flag V X J) (choose : J → ∀ i, L i) : Prop where
  covers : ∀ r j, pass r (F.virtual j) → ∃ k, test (f.arm k) r
  leading : ∀ k r, ¬f.higher test k r →
    (pass r (F.virtual (choose k)) ↔ test (f.arm k) r)
  strict : ∀ k j, F.ge (choose k) j → j ≠ choose k →
    ∀ r, pass r (F.virtual j) → f.higher test k r
  separate : ∀ k, ∃ r, test (f.arm k) r ∧ ¬f.higher test k r

namespace Solution
variable (s : Solution test pass F f choose)
include s

theorem maximal (k : J) (r : R) (h : ¬f.higher test k r) :
    F.maxAt (pass r) (choose k) := by
  intro j y t
  by_contra e
  exact h (s.strict k j y e r t)

variable (c : Decomposition test offer tests offers pass P) (u : F.Exact tests offers)
    (supp : ∀ k, P (f.support k) = F.supports (choose k))
include c u supp

theorem substitute : f.Exact test offer := by
  constructor
  · intro k
    obtain ⟨r,t,h⟩ := s.separate k
    have m := s.maximal k r h
    have w := u.saturated (c.context r) ((s.leading k r h).mpr t) m
    rw [← supp k] at w
    obtain ⟨x,a,_⟩ := (c.rule _ _).mpr w.1
    exact ⟨x,a⟩
  · intro d x a r t
    obtain ⟨j,p⟩ := u.lift (c.context r) ((c.rule d r).mp ⟨x,a,t⟩)
    exact s.covers r j p
  · intro k x a r h
    have m := s.maximal k r h
    rw [← s.leading k r h]
    constructor
    · intro t
      have w := (c.rule _ _).mp ⟨x,a,t⟩
      rw [supp] at w
      obtain ⟨j,p,g,_⟩ := u.expand (c.context r) w (j := choose k) (fun _ => Subset.rfl)
      exact (m j g p) ▸ p
    intro t
    have w := (u.saturated (c.context r) t m).1
    rw [← supp] at w
    obtain ⟨y,b,v⟩ := (c.rule _ _).mpr w
    exact (c.same _ _ _ a b r).mpr v
  intro k d x sub a r t
  by_contra h
  have w := (c.rule _ _).mp ⟨x,a,t⟩
  have m := u.maximal (c.context r) (s.maximal k r h) w (by rw [← supp]; exact c.mono sub.1)
  exact sub.2 (c.inj (m.trans (supp k).symm)).subset

end Solution

end
end FastLDMI.Global.Finder
