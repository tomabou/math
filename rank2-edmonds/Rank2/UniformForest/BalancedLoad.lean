import Rank2.UniformForest.Balanced
import Rank2.UniformForest.BalancedMeter

/-! Access a physical balanced vault without evaluating the list of logical indices. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}


structure Output (I R : Type) where
  L : I → Type
  G : I → Type
  V : I → Wire
  view : R → I
  γ : ∀ i, G i → L i
  l : List I

namespace Output
variable (g : Guard (Output I R)) (d : Layout g.spec.view g.spec.l)
    (v : Box g.spec.view g.spec.γ g.spec.l)
    (r : R) (hr : g.spec.view r ∈ g.spec.l) (hn : g.spec.l.length ≤ n)

set_option maxHeartbeats 440000 in
@[noinline,nospecialize] def apply
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ)
    (x : Storage (v.value A g.spec.V).wire K) :=
  (read (A:=A) (V:=g.spec.V) (c:=c) d v r hr hn).run h x

@[noinline,nospecialize] def get :
    EC (((v.value A g.spec.V).get _ hr).2) c (2*levels n+1) where
  run h x := apply (c:=c) g d v r hr hn h x
  ok := (read d v r hr hn).ok
  same := (read d v r hr hn).same

end Output

@[macro_inline] def readRun (d : Layout view l) (v : Box view γ l) (r : R)
    (hr : view r ∈ l) (hn : l.length ≤ n) :
    EC ((v.value A V).get _ hr).2 c (2*levels n+1) :=
  Guard.call (P:=fun g : Output I R =>
    Layout g.view g.l → ∀ v : Box g.view g.γ g.l, ∀ r : R,
    ∀ hr : g.view r ∈ g.l, g.l.length ≤ n →
      EC ((v.value A g.V).get _ hr).2 c (2*levels n+1))
    Output.get ⟨L,G,V,view,γ,l⟩ d v r hr hn

end Rank2.UniformForest.Balanced

