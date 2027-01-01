import FastLDMI.Blocking.Pipe.Work

/-! The number of new non-shared prefix columns obeys a stronger potential. On a success only the final lower request can consume an unsettled anonymous name. -/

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

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}
variable {F G : Finset X}
omit [Fintype I]

def anon (tag : Option X) := if tag.isSome then 0 else 1

def fee (tag : Option X) (ans : Option (Plan I K)) :=
  if ans.isSome then 1 else anon tag

def Meters (step : Child X Y I K) (okay : Y → Prop) (q : Y → ℕ) :=
  ∀ u, okay u → ∀ t a x y v r R, step u t a x y v r R →
    q v ≤ q u + anon t

theorem anon_le : anon tag ≤ 1 := by
  cases tag <;> simp [anon]

theorem anon_fee : anon tag ≤ fee tag ans := by
  unfold fee
  split
  · exact anon_le
  exact le_rfl

theorem first_charge (s : δ.root i ∈ U) :
    (δ.free b₀ (U.erase (δ.root i))).card + anon (δ.proxy b₀ i) =
      (δ.free b₀ U).card := by
  have z : δ.free b₀ (U.erase (δ.root i)) =
      (δ.free b₀ U).erase (δ.root i) := erase_reserve
  rw [z]
  cases e : δ.proxy b₀ i with
  | none =>
    have n : δ.root i ∈ δ.free b₀ U := mem_filter.mpr ⟨s,e⟩
    exact card_erase_add_one n
  | some a =>
    have n : δ.root i ∉ δ.free b₀ U := fun v => by
      have f : δ.proxy b₀ i = none := (mem_filter.mp v).2
      rw [e] at f
      contradiction
    simp [anon,erase_eq_of_notMem n]

theorem last_charge (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (s : Persists b₀ b₁) (m : i ∈ δ.H)
    (e : b₁.key (δ.ord i) = b₁.key δ.anchor) :
    (δ.free b₁ U).card ≤ (δ.free b₀ (U.erase (δ.root i))).card := by
  have t := w.names.mono s w.diag
  have n : δ.root i ∉ δ.free b₁ U := fun v =>
    (spendable.mp v).2 δ.anchor w.home (e.symm.trans (t.canonical _ (w.diag.later m)))
  have q : δ.free b₁ (U.erase (δ.root i)) = (δ.free b₁ U).erase (δ.root i) := erase_reserve
  rw [erase_eq_of_notMem n] at q
  rw [←q]
  exact card_le_card ((a.sub (erase_subset _ _)).decreases w s)

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
