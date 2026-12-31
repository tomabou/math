import Rank2.UniformForest.InboxLaw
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

open Exterior

variable {J : Journal Y} {v : Exterior.Mail m p}

@[noinline] def either (x y : Bool) := x || y

@[macro_inline] def allowed (l : Layout Y) (v : Exterior.Mail m p) :=
  (List.finRange m).all fun i =>
    either (!l.occupied i) (gate l.physical v i)

theorem permit (h : Holds J v) :
    allowed l v = true ↔ Law J := by
  rw [←lawful l h,allowed,List.all_eq_true]
  unfold either
  constructor
  · intro ht i
    have hx := ht (atRoot Y i) (List.mem_finRange _)
    simp [l.here] at hx
    exact hx
  intro ht i _
  by_cases hi : l.occupied i
  · obtain ⟨j,rfl⟩ := (l.occupied_iff i).mp hi
    exact (Bool.or_eq_true ..).mpr (.inr (ht j))
  simp [hi]

theorem permitted {s : Epoch.Lane m p} {v : Exterior.Mail m p} {l : Layout s.Y}
    {e : Epoch.Departure s}
    (h : Holds e.flight.ledger v) :
    allowed l v = true ↔ e.legal :=
  (permit h).trans ⟨fun q => ⟨q.proper,q.selected⟩,fun q => ⟨q.1,q.2⟩⟩

end Inbox
end Rank2.UniformForest.Interior
