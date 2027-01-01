import FastLDMI.Blocking.Pipe.Bounded

/-! Numerical potential for the two kinds of suffix recursion. Earlier proxies are charged to group joins and newly explored ordinary columns to unused tickets. -/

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

def free (δ : Deck I X) (b : Memo X I K) (U : Finset I) :=
  unspent δ.name δ.ord δ.marked b U

def fuel (δ : Deck I X) (b : Memo X I K) (F : Finset X) (U : Finset I) :=
  b.groups F + (δ.free b U).card

structure Vault (δ : Deck I X) (b : Memo X I K) (F : Finset X)
    (U : Finset I) : Prop where
  endpt : δ.anchor ∈ F
  span : ∀ i ∈ U, δ.ord i ∈ F
  used : F ⊆ b.used

theorem Vault.mono (a : Vault δ b₀ F U) (p : Persists b₀ b₁) :
    Vault δ b₁ F U := ⟨a.endpt,a.span,a.used.trans p.sub⟩

theorem Vault.sub (a : Vault δ b₀ F U) (v : V ⊆ U) :
    Vault δ b₀ F V := ⟨a.endpt,fun _ m => a.span _ (v m),a.used⟩

theorem Vault.decreases (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (p : Persists b₀ b₁) : δ.free b₁ U ⊆ δ.free b₀ U :=
  saves p Subset.rfl (fun _ m => (w.earlier _ m).1) (fun _ v => a.used (a.span _ v))

theorem Vault.fuel (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (p : Persists b₀ b₁) : δ.fuel b₁ F U ≤ δ.fuel b₀ F U :=
  Nat.add_le_add (p.groups_le a.used) (card_le_card (a.decreases w p))

theorem fuel_le : δ.fuel b₀ F U ≤ F.card + U.card :=
  Nat.add_le_add groups_le (card_le_card (filter_subset _ _))

theorem fuel_zero (w : i ∉ δ.free b₀ U) :
    δ.fuel b₀ F (U.erase i) = δ.fuel b₀ F U := by
  unfold free at w
  simp only [Deck.fuel,free,erase_reserve,erase_eq_of_notMem w]

theorem fuel_one (m : i ∈ δ.free b₀ U) :
    δ.fuel b₀ F (U.erase i) + 1 = δ.fuel b₀ F U := by
  unfold free at m
  simp only [Deck.fuel,free,erase_reserve,Nat.add_assoc,card_erase_add_one m]

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
