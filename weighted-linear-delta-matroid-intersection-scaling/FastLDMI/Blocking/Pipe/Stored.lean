import FastLDMI.Blocking.Pipe.Vault

/-! A proxy call is a single earlier query and leaves all ordinary keys unchanged until the response is accepted. -/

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

theorem Sound.stored (w : Sound A S L δ b₀) (m : i ∈ δ.H)
    (v : δ.proxy b₀ i ≠ none) :
    Blank δ.H (δ.value b₀ i) := by
  have q := (w.choice m).2.2
  cases z : δ.proxy b₀ i with
  | none => exact (v z).elim
  | some a =>
    rw [z] at q
    rw [←q.2]
    exact (w.earlier _ q.1).2

theorem Walk.blank (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (n : Blank δ.H x) : b₁.key = b₀.key ∧ t₀ = .leaf := by
  cases p with
  | @done b s t x u r R z p =>
    refine ⟨?_,rfl⟩
    cases r with
    | win => rfl
    | loss => exact record_key
  | win z | loss z => exact ((scan_some z).2.1 (n _ (scan_some z).1)).elim

theorem Vault.returned (w : Sound A S L δ b₀) (a : Vault δ b₀ F U)
    (m : i ∈ δ.H) (s : δ.root i ∈ U) (e : δ.root i ∉ δ.free b₀ U)
    (z : δ.scan b₀ x = some i)
    (p : Walk δ L step b₀ y₀ (δ.proxy b₀ i) (δ.value b₀ i) b₁ y₁ none R t₀) :
    (δ.resume i b₀ b₁).groups F + 1 ≤ b₁.groups F := by
  have n : δ.proxy b₀ i ≠ none := fun f => e (mem_filter.mpr ⟨s,f⟩)
  have h := (p.blank (w.stored m n)).1
  have q : b₁.key (δ.which b₀ i) = b₁.key (δ.ord (δ.root i)) := by
    rw [h,←(w.choice m).2.1,w.names.canonical i (w.diag.later m)]
  refine groups_drop (by rw [q];exact mem_image_of_mem _ (a.span _ s)) a.endpt ?_
  rw [h,←(w.choice m).2.1]
  exact (scan_some z).2.2.1

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
