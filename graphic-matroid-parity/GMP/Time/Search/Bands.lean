import GMP.Time.Search.Pieces

/-!
# Quantile fork and projection onto the path to the hole

The two selected quantiles may be equal, in which case the fork is
precisely their common leaf. With no hole we project to the fork.
-/

namespace GMP.Search.Parcel

open GMP.Cluster hiding Shape
open GMP.Search.Geometry

def shoulder (s : Store) (z v : ℕ) :=
  if v = 0 then z else (lca s z v).1

structure Fork (s : Store) (K : ℕ) (p : Shape) (e f z : ℕ) : Prop where
  ok : Good s K p
  left : region s p e
  right : region s p f
  order : e ≤ f
  valid : Valid K z
  above : ancestor s p.1 z
  ownsLeft : owns s z e
  ownsRight : owns s z f
  least : ∀ i, Valid K i → owns s i e → owns s i f → ancestor s i z

structure Projection (s : Store) (K : ℕ) (p : Shape) (z w : ℕ) : Prop where
  valid : Valid K w
  above : ancestor s p.1 w
  fork : ancestor s w z
  bottom : underneath s K w p.2
  least : ∀ i, Valid K i → ancestor s i z → underneath s K i p.2 → ancestor s i w

variable {s : Store} {N K H u v w z e f x : ℕ} {p a b : Shape}
  (l : GMP.Near.Physical s N K H)

include l

theorem find (g : Good s K p) (a : region s p e) (b : region s p f) (le : e ≤ f) :
    Fork s K p e f (GMP.Near.pivot s e f) := by
  obtain ⟨t,x,y,least⟩ := l.pivot (g.range l a) (g.range l b)
  exact ⟨g,a,b,le,t,least _ g.top a.1 b.1,x,y,least⟩

theorem Fork.project (h : Fork s K p e f z) :
    Projection s K p z (shoulder s z p.2) := by
  rcases h.ok.bottom with missing|⟨hv,uv⟩
  · rw [shoulder,ite_eq_left missing]
    exact ⟨h.valid,h.above,ancestor.refl _ _,.inl missing,fun _ _ a _ => a⟩
  let q := l.common z h.valid p.2 hv
  rw [shoulder,ite_eq_right (Nat.ne_of_gt hv.1)]
  refine ⟨q.valid,q.least _ h.ok.top h.above uv,q.left,.inr ⟨hv,q.right⟩,?_⟩
  intro i hi zi vi
  exact q.least _ hi zi (vi.resolve_left (Nat.ne_of_gt hv.1)).2

theorem Fork.same_leaf (h : Fork s K p e f z) (eq : e = f) : z ≤ N := by
  have he := h.ok.range l h.left
  obtain ⟨ok,first⟩ := l.rank _ he
  have t := l.start (l.lift ok)
  rw [first] at t
  have a := h.least _ (l.lift ok) t (eq ▸ t)
  have b := (l.owns_leaf he).mp h.ownsLeft
  exact (l.same h.valid (l.lift ok) b a).trans_le ok.2

theorem Fork.straddles (h : Fork s K p e f z) (large : N < z) :
    e < GMP.Near.middle s z ∧ GMP.Near.middle s z ≤ f := by
  have q := l.junction z large h.valid.2
  have low : e < GMP.Near.middle s z := by
    by_contra! bad
    have v := h.least _ q.right ((l.right h.valid large).mpr ⟨h.ownsLeft,bad⟩)
      ((l.right h.valid large).mpr ⟨h.ownsRight,bad.trans h.order⟩)
    exact (q.right_lt l.toLayout h.valid).ne (l.same q.right h.valid v (q.right_inside l.toLayout))
  refine ⟨low,?_⟩
  by_contra! bad
  have v := h.least _ q.left ((l.left h.valid large).mpr ⟨h.ownsLeft,low⟩)
    ((l.left h.valid large).mpr ⟨h.ownsRight,bad⟩)
  exact (q.left_lt l.toLayout h.valid).ne (l.same q.left h.valid v (q.left_inside l.toLayout))

theorem Fork.outer (h : Fork s K p e f z) (a : Projection s K p z w) :
    Piece s K H p e f (p.1,w) :=
  outer_piece l h.ok a.valid a.above a.bottom h.left (a.fork.owns h.ownsLeft)
    (a.fork.owns h.ownsRight)

theorem Fork.padding (h : Fork s K p e f z) (a : Projection s K p z w) :
    Piece s K H p e f (w,w) :=
  zero_piece l h.ok a.valid a.above a.bottom h.left (a.fork.owns h.ownsLeft) f

theorem Projection.hole (a : Projection s K p z w) (h : Fork s K p e f z) (ne : w ≠ z) :
    Valid K p.2 ∧ ancestor s w p.2 ∧ w ≠ p.2 := by
  have present : p.2 ≠ 0 := fun miss => ne
    (l.same a.valid h.valid a.fork (a.least z h.valid (ancestor.refl _ _) (.inl miss)))
  obtain ⟨v,below⟩ := a.bottom.resolve_left present
  exact ⟨v,below,fun eq => h.left.2 (eq ▸ a.fork.owns h.ownsLeft)⟩

end GMP.Search.Parcel

