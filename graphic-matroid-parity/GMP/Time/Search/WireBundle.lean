import GMP.Time.Search.WireOrder

/-!
# A checked convention for append-only arc batches
-/

namespace GMP.Search.Wire

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Atlas.Tree} {K N H i j e : ℕ}

abbrev Batch := Array Lane
abbrev Relation := Pin → Pin → Prop

structure Bundle (l : List Lane) (R : Relation) : Prop where
  sound : ∀ e ∈ l, e ≠ skip → ∃ u v, e = arrow u v ∧ R u v
  complete : ∀ ⦃u v⦄, R u v → arrow u v ∈ l

def Added (x y : Batch) (R : Relation) :=
  ∃ t, y.toList = x.toList ++ t ∧ Bundle t R

variable {x y z : Batch} {l r : List Lane} {P Q R : Relation} {u v : Pin}

theorem Bundle.mem (a : Bundle l P) : arrow u v ∈ l ↔ P u v := by
  refine ⟨?_,fun h => a.complete h⟩
  intro h
  obtain ⟨u',v',q,t⟩ := a.sound _ h (by intro z; cases z)
  obtain ⟨rfl,rfl⟩ := arrow_iff.mp q
  exact t

theorem Bundle.join (a : Bundle l P) (b : Bundle r Q)
    (e : ∀ u v, R u v ↔ P u v ∨ Q u v) : Bundle (l++r) R := by
  constructor
  · intro x h n
    rcases List.mem_append.mp h with s|s
    · obtain ⟨u,v,t,d⟩ := a.sound _ s n
      exact ⟨_,_,t,(e _ _).mpr (.inl d)⟩
    obtain ⟨u,v,t,d⟩ := b.sound _ s n
    exact ⟨_,_,t,(e _ _).mpr (.inr d)⟩
  intro u v h
  rw [List.mem_append,a.mem,b.mem]
  exact (e u v).mp h

theorem Added.join (a : Added x y P) (b : Added y z Q)
    (e : ∀ u v, R u v ↔ P u v ∨ Q u v) : Added x z R := by
  obtain ⟨l,f,h⟩ := a
  obtain ⟨r,g,t⟩ := b
  exact ⟨_,by rw [g,f,List.append_assoc],h.join t e⟩

theorem Added.change (a : Added x y P) (e : ∀ u v, R u v ↔ P u v) : Added x y R := by
  rw [show R = P from funext fun u => funext fun v => propext (e u v)]
  exact a

def publish (z : Lane × Batch) := Cost.appendCell (z.2,z.1)

theorem append_checked : Checked Bit (Cost.appendCell (Y:=Lane)) :=
  .appendCell (.scalar lane_scalar)

theorem publish_checked : Checked Bit publish := by certify_cost [append_checked]

theorem publish_eq (e : Lane) (x : Batch) : publish (e,x) = (x.push e,4) := rfl

end GMP.Search.Wire

