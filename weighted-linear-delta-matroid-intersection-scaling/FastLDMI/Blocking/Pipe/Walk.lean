import FastLDMI.Blocking.Pipe.Child

/-! Rank-one depth-first traversal. The second subtree resumes the current scan after a confirmed child failure. -/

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
omit [Fintype I]

def resume (δ : Deck I X) (i : I) (b c : Memo X I K) :=
  c.link (δ.which b i) δ.anchor (c.hold δ.anchor)

def lift (δ : Deck I X) (L : Finset I) (i : I) (c : Memo X I K) (p : Plan I K) :=
  Plan.add i (.put (c.hold (δ.ord i)) L (c.val (δ.ord i)) p)

inductive Walk (δ : Deck I X) (L : Finset I) (step : Child X Y I K) :
    Memo X I K → Y → Option X → (I → K) →
    Memo X I K → Y → Option (Plan I K) → Finset I → Lane.Tree I → Prop
  | done {b s t x u r R} :
      δ.scan b x = none →
      step s t δ.anchor (erase δ.H x) (b.val δ.anchor) u r R →
      Walk δ L step b s t x (commit b δ.anchor r) u (planOf r) R .leaf
  | win {b c s t x u i p R tr} :
      δ.scan b x = some i →
      Walk δ L step b s (δ.proxy b i) (δ.value b i) c u (some p) R tr →
      Walk δ L step b s t x c u (some (δ.lift L i c p)) (insert i R) (.fork i tr .leaf)
  | loss {b c d s t x u v i p R U tr st} :
      δ.scan b x = some i →
      Walk δ L step b s (δ.proxy b i) (δ.value b i) c u none R tr →
      Walk δ L step (δ.resume i b c) u t x d v p U st →
      Walk δ L step b s t x d v p (insert i (R ∪ U)) (.fork i tr st)

theorem Walk.persists (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀) :
    Persists b₀ b₁ := by
  induction p with
  | done => exact commits
  | win _ _ ih => exact ih
  | loss _ _ _ ih jh => exact ih.chain (Persists.link.chain jh)

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
