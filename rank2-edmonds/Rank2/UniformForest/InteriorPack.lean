import Rank2.UniformForest.InteriorProduce
import Rank2.UniformForest.BalancedGroup

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets Queue

variable {g : Inner.Catalogue d m}
    {D : Depot A m (Channel p) Unit} {X : Pointers Y.forest.active p}
    {l : Layout Y} {o : Report Y}

abbrev Chosen (o : Report Y) := ↥(o.view.reply.chosen)

abbrev Proofs (o : Report Y) (i : Chosen o) := Inner.Defect (Inner.size Y.forest i.val)
abbrev Deltas (o : Report Y) (i : Chosen o) := Point (Inner.size Y.forest i.val)
abbrev Participant (o : Report Y) := Marked o.view.reply.chosen

noncomputable def order (o : Report Y) : List (Chosen o) := serial (Inner.key Y.forest)

abbrev Crate (o : Report Y) :=
  Balanced.Box (which (U:=o.view.reply.chosen))
    (fun _ => id : ∀ i, Proofs o i → Proofs o i) (order o)

namespace Crate
noncomputable def view (A : Wire) (x : Crate o) : Inner.Storage Y.forest o.view.reply.chosen :=
  x.value A (Deltas o)

@[macro_inline] def plan (u : Lists l o) :
    Balanced.Layout (which (U:=o.view.reply.chosen)) (order o) :=
  u.third.layout (key:=Inner.key Y.forest) (fun _ => rfl)

theorem length (o : Report Y) : (order o).length ≤ m := by
  rw [order,serial_length,Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (Y.cover.bound.trans (Charge.count_le _))

@[macro_inline] def compile (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (z : EC Z c b) (_u : Lists l o)
    (x : Pins X) (hc : a+4096 ≤ c) (i : Participant o) :
    FF (Inner.constructors Z D g Y.forest o.view.reply.chosen (o.view.columns X)
      (which i)) (c+3) (searchCost m b t) :=
  (produce h v z l i.val (x.project i.val) hc).relabel
    (by rw [x.column_eq i];rfl)

abbrev budget (m b t : ℕ) := 1+Balanced.fee (searchCost m b t) m+2

@[macro_inline] def pack (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (z : EC Z c b) (u : Lists l o)
    (x : Pins X) (hc : a+4096 ≤ c) :
    FF' (Inner.pack Z D g Y.forest o.view.reply.chosen (o.view.columns X))
      (view (o:=o) A) (c+3) (budget m b t) :=
  (Balanced.buildRun (f:=Inner.constructors Z D g Y.forest o.view.reply.chosen (o.view.columns X))
    (γ:=(fun _ => id : ∀ i, Proofs o i → Proofs o i))
    (plan u) (length o) (compile h v z u x hc)).retain

end Crate
end Rank2.UniformForest.Interior
