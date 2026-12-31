import Rank2.UniformForest.BalancedGroup

/-! Separate the balanced traversal from its client-specific labels
and code. All dependent indices occur in an erased guard. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

namespace Task
variable (g : Guard (Task A I R)) (d : Layout g.spec.view g.spec.l)
    (hn : g.spec.l.length ≤ n)
    (e : ∀ r, FF' (g.spec.f (g.spec.view r)) (g.spec.γ (g.spec.view r)) c b)

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def retainRun
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  (build d hn e).retain.run h x

@[noinline,nospecialize] def retaining :
    FF' (Flow.balanced g.spec.f g.spec.l).retain
      (Box.value (view:=g.spec.view) (γ:=g.spec.γ) A g.spec.V) c (1+fee b n+2) where
  run h x := retainRun g d hn e h x
  ok := (build d hn e).retain.ok
  same := (build d hn e).retain.same
end Task

@[macro_inline] def saved (d : Layout view l) (hn : l.length ≤ n)
    (e : ∀ r, FF' (f (view r)) (γ (view r)) c b) :
    FF' (Flow.balanced f l).retain (Box.value (view:=view) (γ:=γ) A V) c (1+fee b n+2) :=
  Guard.call (P:=fun g : Task A I R =>
    Layout g.view g.l → g.l.length ≤ n →
    (∀ r, FF' (g.f (g.view r)) (g.γ (g.view r)) c b) →
    FF' (Flow.balanced g.f g.l).retain
      (Box.value (view:=g.view) (γ:=g.γ) A g.V) c (1+fee b n+2))
    Task.retaining ⟨L,G,V,view,γ,f,l⟩ d hn e

end Rank2.UniformForest.Balanced

