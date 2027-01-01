import FastLDMI.Global.Finder.RequestTied

/-! # The weighted subproblem contract without selected ray realizations

The caller receives the physical record. Existential candidates in `proposal` remain
quantified propositions. No representative plane is chosen for any returned row. -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.ChoiceErase
open Polar Bundle Arms Arbor Numeric.Dispatch TS2.Recursive Scaling Global.Finder
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {k : V} {u : Record V K} {S : Table V K} {W : Finset V → Prop}
  {a N γ c : ℕ}

def stronger (u : Record V K) (i : u.indices) (r : V → K) : Prop :=
  ∃ j : u.indices, u.height i < u.height j ∧ r ⬝ᵥ u.vector j ≠ 0

structure VectorExact (k : V) (u : Record V K) (S : Table V K)
    (W : Finset V → Prop) : Prop where
  exists_arm : ∀ i : u.indices, ∃ x, proposal k S W (u.pick i) x
  covers : ∀ d x, proposal k S W d x → ∀ r, x.reads r →
    ∃ j : u.indices, r ⬝ᵥ u.vector j ≠ 0
  leading : ∀ i : u.indices, ∀ x, proposal k S W (u.pick i) x →
    ∀ r, ¬stronger u i r → (x.reads r ↔ r ⬝ᵥ u.vector i ≠ 0)
  strict : ∀ i : u.indices, ∀ d x, u.pick i ⊂ d → proposal k S W d x →
    ∀ r, x.reads r → stronger u i r

/-- All four fields of the old contract inspect only rows, labels, and heights.
In particular none of the selected flag planes need to be computed. -/
theorem exact_iff (b : Board k u) : b.exact S W ↔ VectorExact k u S W :=
  ⟨fun t => ⟨t.exists_arm,t.covers,t.leading,t.strict⟩,
   fun t => ⟨t.exists_arm,t.covers,t.leading,t.strict⟩⟩

theorem exact_record_iff :
    (∃ b : Board k u, b.exact S W) ↔ Board k u ∧ VectorExact k u S W :=
  ⟨fun ⟨b,h⟩ => ⟨b,(exact_iff b).mp h⟩, fun ⟨b,h⟩ => ⟨b,(exact_iff b).mpr h⟩⟩

open Global.Finder.Tied

/-- The same weighted task, including the very same metered run and bound,
with the output clause written directly in terms of vectors. -/
structure DirectVerified (p : Process V K a) (N γ c : ℕ) : Prop where
  det : Task.Deterministic p
  run : ∀ {P : Input V K} {C : V → Prop} {h : V} {q : V → ℤ} {L : Matrix V V K}
      {t : Twig V K} {e : Fin a → V} {k : Fin a},
    Alt P.mat → Honest P → Real P C h q L t → Span C e → e k = h →
    (∀ i, C i → P.mate i ≠ i) →
    ∃ u, Task.Under p (P.mate,h,k,t,e) u (due N γ c a) ∧
      u.indices = univ ∧ (Board k u ∧ VectorExact k u (P.tile e q L) (· ⊆ univ)) ∧
      (∀ i, u.height i ≤ (u.pick i).card) ∧
      (∃ Y : Global.Badge.Info V K, Y.read e = u ∧ TS2.Glue.Done P C h q L Y)

theorem verified_iff {p : Process V K a} :
    Verified p N γ c ↔ DirectVerified p N γ c := by
  constructor
  · intro m
    refine ⟨m.det,?_⟩
    intro P C h q L t e k alt hon real span hk fixed
    obtain ⟨u,run,full,board,ht,done⟩ := m.run alt hon real span hk fixed
    exact ⟨u,run,full,exact_record_iff.mp board,ht,done⟩
  · intro m
    refine ⟨m.det,?_⟩
    intro P C h q L t e k alt hon real span hk fixed
    obtain ⟨u,run,full,board,ht,done⟩ := m.run alt hon real span hk fixed
    exact ⟨u,run,full,exact_record_iff.mpr board,ht,done⟩

end
end FastLDMI.Audit.ChoiceErase
