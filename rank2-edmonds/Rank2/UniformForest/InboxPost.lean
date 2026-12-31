import Rank2.UniformForest.InboxLock
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue UniformDense
open scoped Classical

namespace Inbox
variable {D : Support m} {l : Layout Y} {o : Report Y} {r₀ : Ref Y}
    {x : Pointers Y.forest.active p} {t : Ticket o}
    {v : Vote m p}
    {n₀ : Notes m p}


@[macro_inline] def post (l : Layout Y) (n₀ : Notes m p) (t : Ticket o)
    (b : Signal t) (v : Pins x) :
    Run (Exterior.Mail m p) :=
  let a := pinned l t
  let i := locks l t v a.val
  let r := routes l t b
  ⟨⟨n₀,i.val,r.val⟩,a.work+i.work+r.work+16,max a.peak (max i.peak r.peak)⟩

abbrev postage (m : ℕ) := fillW m 192 + fillW m 256 + fillW m 384 + 16

theorem posted (l : Layout Y) (h : Coded Y.stamp n₀)
    (t : Ticket o) (b : Signal t) (v : Pins x) (A : Wire) :
    Post (post l n₀ t b v) (postage m) 0
      (Exterior.Holds (Visit.journal x (t.view A))) := by
  have ha := pinned_ok l t
  have hi := locks_ok l t v ha.val A
  have hr := routes_ok l t b x A
  exact ⟨⟨h,hi.val.1,hi.val.2,hr.val⟩,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ha.work hi.work) hr.work) _,
    max_le ha.peak (max_le hi.peak hr.peak)⟩

@[noinline,nospecialize] def stamp (y : Guard (Binder A m d p))
    (l : Layout y.spec.Y) (n₀ : Notes m p) (o : Report y.spec.Y)
    (t : Ticket o) (b : Signal t) (v : Pins y.spec.X) :=
  post l n₀ t b v

end Inbox
end Rank2.UniformForest.Interior
