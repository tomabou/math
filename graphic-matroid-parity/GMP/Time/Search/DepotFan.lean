import GMP.Time.Search.DepotLift

/-!
# Equivalence of the physical child outputs and inherited incidences
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

namespace Cut

variable (h : Cut g z i w)
include h

theorem point (v : z.site.created (z.site.expand i w) j) (q : p.src = true)
    (r : regionAt (z.site.expand i w).board (z.site.expand i w).tree j p.rank) :
    stays z.site i p :=
  ⟨h.large,(seen_point q).mpr (h.inside v _ r)⟩

theorem transfer_iff (p : Piece) (u v : Pin) :
    posting p (inherited z.site (z.site.expand i w) p) u v ↔
      ∃ j, z.site.created (z.site.expand i w) j ∧
        stays z.site i p ∧ transfer (z.site.expand i w) j p u v := by
  cases q : p.src with
  | true =>
    simp only [posting,inherited,q,ite_true,Print.source,Site.inheritedIn,transfer]
    constructor
    · rintro ⟨r,⟨j,n,m,d⟩⟩
      exact ⟨j,n,h.point n q m,m,r,d⟩
    rintro ⟨j,n,_,m,r,d⟩
    exact ⟨r,j,n,m,d⟩
  | false =>
    simp only [posting,inherited,q,Bool.false_eq_true,ite_false,Print.sink,Site.inheritedOut,
      transfer,stays_path q]
    constructor
    · rintro ⟨⟨j,n,m,d⟩,r⟩
      rw [h.parent n] at m
      exact ⟨j,n,m,d,r⟩
    rintro ⟨j,n,m,d,r⟩
    exact ⟨⟨j,n,by rw [h.parent n]; exact m,d⟩,r⟩

theorem fan_iff (u v : Pin) :
    fan (z.site.expand i w) z.site.tree.count (z.entries i) 5 u v ↔
      ∃ p ∈ z.history, posting p (inherited z.site (z.site.expand i w) p) u v := by
  constructor
  · rintro ⟨t,n,p,s,r⟩
    obtain ⟨x,y⟩ := kept.mp s
    exact ⟨p,x,(h.transfer_iff p u v).mpr ⟨_,h.child n,y,r⟩⟩
  rintro ⟨p,m,e⟩
  obtain ⟨j,n,k,t⟩ := (h.transfer_iff p u v).mp e
  obtain ⟨d,l,rfl⟩ := (Site.created_iff h.leaf.1).mp n
  exact ⟨d,l,p,kept.mpr ⟨m,k⟩,t⟩

theorem fixed_iff (u v : Pin) :
    (z.site.expand i w).fixed u v ↔
      z.site.fixed u v ∨ Session.newRows z.site (z.site.expand i w) u v := by
  constructor
  · rintro ⟨j,n,e⟩
    by_cases s : z.site.tree.node j
    · exact .inl ⟨j,s,(h.adjust.static s).mp e⟩
    exact .inr ⟨j,⟨n,s⟩,e⟩
  rintro (⟨j,n,e⟩|⟨j,n,e⟩)
  · exact ⟨j,h.adjust.node n,(h.adjust.static n).mpr e⟩
  exact ⟨j,n.1,e⟩

end Cut

theorem posted (a b : Site) (E : Posts) (p : Piece) (u v : Pin) :
    posting p (lift a b E p) u v ↔ posting p (E p) u v ∨ posting p (inherited a b p) u v := by
  cases h : p.src <;> simp [posting,h,lift,Print.sink,Print.source,and_or_left,or_and_right]

theorem Cut.extra_iff (h : Cut g z i w) (m : Canopy.Store) (b : VEB.Index)
    (E : Posts) (u v : Pin) :
    direct (settled z i w m b) (lift z.site (z.site.expand i w) E) u v ↔
      direct z E u v ∨ extra z i w u v := by
  simp only [direct,settled,Rack.branch,h.fixed_iff,posted,and_or_left,exists_or,extra,h.fan_iff]
  exact or_or_or_comm

end GMP.Search.Depot

