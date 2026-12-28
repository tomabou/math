import GMP.Time.Search.WireSources

/-!
# Static arcs preserve exactly the second-coordinate test
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin}

attribute [local irreducible] hit readBit combine emits

namespace Valid

variable (w : Valid a N K H)
include w

theorem side_limit (o : Off a.tree i 0 j) (t : ℕ) : a.pick i j t < 32 :=
  (slice_price w.layout.toLayout w.graphic (w.tiling.bounded o.node) (a.band i 0) t).1

theorem slice_eq (o : Off a.tree i 0 j) (f t : ℕ) :
    value (readBit (a.directTag j f,a.pick i j t)) =
      value (dot 5 (a.directTag j f) (a.pick i j t)) :=
  direct _ (w.side_limit o _)

theorem cut_limit (n : a.tree.node j) (q : a.room j d) (i t : ℕ) : a.cut i j d t < 1024 :=
  (bisect_price w.layout.toLayout w.graphic (w.can_see n q) (a.band i (d+1)) t).1

theorem propagate (r : f ≤ N) (n : a.tree.node i) (e : a.Static i u v)
    (x : a.carries c f k u) : a.carries c f k v := by
  cases e with
  | link =>
    obtain ⟨_,⟨b,h,_⟩,q,m⟩ := x
    exact ⟨rfl,⟨b,h,.inl rfl⟩,q,m⟩
  | rise _ _ g =>
    obtain ⟨_,m,d,z⟩ := x
    exact ⟨rfl,w.inherited m g,d,by rw [← z,w.conveys n g r m.2.1]⟩
  | select y _ _ t z =>
    obtain ⟨_,m,d,u⟩ := x
    exact ⟨rfl,m,y,t,by rwa [d,u]⟩
  | @one j y t q vy rt o =>
    obtain ⟨_,m,_,_,u⟩ := x
    refine ⟨rfl,n,q,vy,rt,value (dot 5 (a.directTag j f) (a.pick i j t)),?_,?_⟩
    · rw [emits]
      exact ⟨j,o,m.2.1,rfl⟩
    unfold hit at u
    rw [w.slice_eq o] at u
    exact u
  | @low d y t q vy rt =>
    obtain ⟨_,_,_,_,_,b,v,u⟩ := x
    exact ⟨rfl,n,q,vy,rt,b,by rw [emits]; exact .inl v,u⟩
  | @high d y t q vy rt =>
    obtain ⟨_,_,_,_,_,b,v,u⟩ := x
    exact ⟨rfl,n,q,vy,rt,b,by rw [emits]; exact .inr v,u⟩

end Valid

end GMP.Search.Wire.Site

