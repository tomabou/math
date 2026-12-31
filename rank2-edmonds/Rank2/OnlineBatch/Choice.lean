import Rank2.Online.Skip

/-! A single comparison selects a lazy continuation. The caller
provides its word predicate and both branch costs. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large
variable {A B : Wire} {I J : Type} {c a : ℕ} {p : Flow A B I} {v : J → I}

@[macro_inline] def onTest (t : Prop) [Decidable t] (l : t → EF' p v c a)
    (r : ¬ t → EF' p v c a) : EF' p v c (a+1) where
  run h x :=
    let f := if ht : t then l ht else r ht
    tick (f.run h x) 48
  ok := by
    intro K _ _ N h x y hx
    dsimp only
    generalize (if ht : t then l ht else r ht) = f
    obtain ⟨z,w,hf,hr,hp⟩ := f.ok h hx
    exact ⟨z,w,hf,hr,hp.charge (by decide)⟩
  same := by
    intro K _ _ h g x
    dsimp only
    generalize (if ht : t then l ht else r ht) = f
    exact (f.same h g x).tick 48

end Rank2.Online.Batch
