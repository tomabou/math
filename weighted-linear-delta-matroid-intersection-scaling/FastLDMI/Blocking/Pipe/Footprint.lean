import FastLDMI.Blocking.Pipe.Drain

/-! An origin is charged by the scanned row even when the lookup uses a different member of its period class. -/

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

def origins (δ : Deck I X) (t : Lane.Tree I) := t.visited.image δ.root

theorem includes :
    δ.origins (.fork i t₁ t₂) = insert (δ.root i) (δ.origins t₁ ∪ δ.origins t₂) := by
  rw [origins,Lane.Tree.visited,image_insert,image_union];rfl

theorem Walk.smaller (r : Good A S L δ.H okay step)
    (w : Sound A S L δ b₀) (v : okay y₀) (m : i ∈ δ.H)
    (p : Walk δ L step b₀ y₀ (δ.proxy b₀ i) (δ.value b₀ i) b₁ y₁ ans R t₀)
    (n : δ.origins t₀ ⊆ U) :
    δ.origins t₀ ⊆ U.erase (δ.root i) := by
  obtain ⟨s,f⟩ := p.scope r w v
  intro j e
  refine mem_erase.mpr ⟨?_,n e⟩
  obtain ⟨k,t,rfl⟩ := mem_image.mp e
  exact ne_of_lt ((w.diag.roots _ (w.diag.later (s t))).2.2.trans_lt
    (f _ (w.first m) _ t))

theorem Walk.covers (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀) :
    t₀.visited ⊆ R := by
  induction p with
  | done => exact empty_subset _
  | win z l ih => exact insert_subset_insert _ (union_subset ih (empty_subset _))
  | loss z l f ih jh => exact insert_subset_insert _ (union_subset_union ih jh)

theorem Walk.paid (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀) :
    δ.origins t₀ ⊆ R.image δ.root := image_mono _ p.covers

def spare (U : Finset I) (ans : Option (Plan I K)) := if ans.isSome then U.card else 0

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
