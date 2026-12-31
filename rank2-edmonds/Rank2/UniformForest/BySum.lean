import Rank2.UniformForest.Sequence

/-! Branch on the actual sum tag, keeping proof-only labels out of
both executable closures. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}

@[macro_inline] def FF'.bySum {γ : Type} (z : β ⊕ γ)
    (l : ∀ i, z=.inl i → FF' p view c b)
    (r : ∀ i, z=.inr i → FF' p view c b) : FF' p view c b where
  run h y := match (generalizing:=false) he : z with
    | .inl i => (l i he).run h y
    | .inr i => (r i he).run h y
  ok := by
    intro K _ _ N h x y hx
    cases z with
    | inl i => exact (l i rfl).ok h hx
    | inr i => exact (r i rfl).ok h hx
  same := by
    intro K _ _ h g y
    cases z with
    | inl i => exact (l i rfl).same h g y
    | inr i => exact (r i rfl).same h g y

end Rank2.Online

