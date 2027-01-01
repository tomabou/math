import FastLDMI.Blocking.Pipe.Stored

/-! Amortization in a failed child. A fresh ordinary label loses one ticket. A stored earlier proxy forces a strict group-count decrease. -/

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

theorem Vault.keep (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (p : Persists b₀ b₁) (i : I) :
    δ.fuel b₁ F U + δ.fuel b₀ F (U.erase i) ≤
    δ.fuel b₁ F (U.erase i) + δ.fuel b₀ F U := by
  by_cases n : i ∈ δ.free b₁ U
  · have q := fuel_one (F:=F) n
    have r := fuel_one (F:=F) (a.decreases w p n)
    omega
  rw [fuel_zero n]
  by_cases e : i ∈ δ.free b₀ U
  · have y := fuel_one (F:=F) e
    omega
  rw [fuel_zero e]

theorem Vault.spend (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (s : δ.root i ∈ U) (z : δ.scan b₀ x = some i)
    (p : Walk δ L step b₀ y₀ (δ.proxy b₀ i) (δ.value b₀ i) b₁ y₁ none R t₀)
    (q : Sound A S L δ b₁)
    (k : (δ.resume i b₀ b₁).key (δ.ord i) = (δ.resume i b₀ b₁).key δ.anchor) :
    δ.fuel (δ.resume i b₀ b₁) F U + δ.fuel b₀ F (U.erase (δ.root i)) + 1 ≤
    δ.fuel b₁ F (U.erase (δ.root i)) + δ.fuel b₀ F U := by
  have m := (scan_some z).1
  have l : Persists b₁ (δ.resume i b₀ b₁) := Persists.link
  have f := a.mono p.persists
  have v := f.decreases q l
  by_cases n : δ.root i ∈ δ.free b₀ U
  · have h := q.names.mono l q.diag
    have j : δ.root i ∉ δ.free (δ.resume i b₀ b₁) U :=
      fun g => (spendable.mp g).2 δ.anchor w.home
        (k.symm.trans (h.canonical _ (w.diag.later m)))
    rw [←fuel_zero j]
    have r := (f.sub (erase_subset (δ.root i) U)).fuel q l
    have u := fuel_one (F:=F) n
    omega
  have b := a.returned w m s n z p
  rw [fuel_zero n]
  have d := card_le_card v
  have t : δ.root i ∉ δ.free b₁ U := fun g => n (a.decreases w p.persists g)
  rw [fuel_zero t]
  unfold Deck.fuel
  omega

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
