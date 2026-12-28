import GMP.Time.Search.WireClosure

/-!
# No incidence lost through a gate transfer
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

attribute [local irreducible] emits readBit combine

structure Delivery (a : Site) (c f : ℕ) (k : TypeId) (R : Pin → Prop) : Prop where
  col : a.col k
  ports : ∀ i w, a.here c f i w → R (.port a.site i w k (a.directTag i f))
  step : ∀ {i u v}, a.tree.node i → a.Static i u v → R u → R v

namespace Delivery

variable {R : Pin → Prop} {b : Bit} {r : Bool}
variable (v : Delivery a c f k R)
include v

theorem gate (x : a.here c f i r) (m : a.row y) (u : t < 34)
    (z : a.hit y k (a.directTag i f) t) : R (.gate a.site i r y t) :=
  v.step x.1 (.select m v.col (tag_price _ _ _).1 u z) (v.ports _ _ x)

variable (w : Valid a N K H)
include w

theorem span (n : a.tree.node i) (q : a.room i d) (m : a.row y) (u : t < 1024)
    (e : emits a.board a.tree f b d i t) (x : acceptsAt a.film y k b) :
    R (.span a.site i d y t) := by
  induction d generalizing i t with
  | zero =>
    rw [emits] at e
    obtain ⟨j,o,p,h⟩ := e
    apply v.step n (.one q m u o)
    apply v.gate ⟨o.node,p,.inl rfl⟩ m ((w.side_limit o t).trans (by decide : 32 < 34))
    unfold hit
    rw [w.slice_eq o]
    rw [← h] at x
    exact x
  | succ d ih =>
    rw [emits] at e
    obtain ⟨nf,lg⟩ := w.tiling.halves n q.2
    have d' := Nat.lt_of_succ_lt q.1
    rcases e with lo|hi
    · have r : a.room i d := ⟨d',double_step q.2⟩
      exact v.step n (.low q m u) (ih n r (w.cut_limit n r i t) lo)
    have r : a.room (a.tree.path i d) d := ⟨d',lg⟩
    exact v.step n (.high q m u) (ih nf r (w.cut_limit nf r i t) hi)

theorem complete (u : a.carries c f k i') : R i' := by
  cases i' with
  | pole => contradiction
  | port =>
    obtain ⟨rfl,x,rfl,rfl⟩ := u
    exact v.ports _ _ x
  | gate =>
    obtain ⟨rfl,x,m,t,u⟩ := u
    exact v.gate x m t u
  | span =>
    obtain ⟨rfl,n,q,m,t,_,e,x⟩ := u
    exact v.span w n q m t e x

end Delivery

end GMP.Search.Wire.Site

