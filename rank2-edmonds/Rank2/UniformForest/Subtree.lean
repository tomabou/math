import Rank2.UniformForest.Located
import Rank2.Forest.Inquiry

/-! A compressed component. The fixed order on its vertices comes
from a contiguous slice of the order-by-owner directory. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Component

@[macro_inline] def place (r : Road m) : Fin r.size ↪ Fin m :=
  ⟨r.point,(r.valid.increasing r.bucket).injective⟩

theorem covers (hr : r.Fits B) : Covers (place r) B := by
  intro i
  rw [points_cover B i]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.cast hr.card.symm j,(hr.atIndex _).trans (by simp)⟩
  rintro ⟨j,rfl⟩
  exact ⟨Fin.cast hr.card j,(hr.atIndex _).symm⟩

theorem transport {x : Fin n ↪ Fin m} (h : n=k)
    (hx : ∀ j, x j = σ (Fin.cast h j))
    (he : Covers x B) (hs : Covers σ B)
    (P : ∀ k, ∀ q : Fin k ↪ Fin m, Covers q B → Type 1) :
    P n x he = P k σ hs := by
  subst k
  have hy : x=σ := Function.Embedding.ext hx
  subst x
  rfl

theorem adapt (hr : r.Fits B)
    (P : ∀ k, ∀ q : Fin k ↪ Fin m, Covers q B → Type 1) :
    P r.size (place r) (covers hr) = P (count B) (points B) (points_cover B) :=
  transport hr.card hr.atIndex _ _ P

theorem width_le (hr : r.Fits B) : r.size ≤ m :=
  hr.card.le.trans (Charge.count_le _)

@[macro_inline] def parent (D : Sheet m) (r : Road m) (i : Fin r.size) :=
  (r.seek (D.read (r.point i)).parent).getD i

theorem local_number (_hr : r.Fits B) (i : Fin r.size) : r.seek (place r i) = some i := by
  have hx := (r.valid.belongs r.bucket i).2
  unfold Road.seek
  change (r.number (r.point i)).bind _ = _
  change r.number (r.point i) = some i.val at hx
  rw [hx]
  simp

theorem parent_eq (l : Queue.Layout Y) (o : Queue.Ref Y) :
    parent l.physical (l.road o) =
      (subTree (Y.forest.tree o.idx) (covers (l.fits o))).parent := by
  funext i
  have hs := mem (covers (l.fits o)) i
  unfold parent
  rw [l.valid.parent]
  change ((l.road o).seek (Y.cover.parent (place (l.road o) i))).getD i = _
  rw [Y.cover.parent_on _ _ hs]
  rw [← Component.parent _ (covers (l.fits o)),local_number (l.fits o)]
  rfl

end Rank2.UniformForest.Interior
