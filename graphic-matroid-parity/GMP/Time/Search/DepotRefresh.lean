import GMP.Time.Search.DepotRecent

/-!
# Refreshing the joint incidence certificate upon a new registration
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

variable {Q : Pin → Prop}

def install (E : Posts) (p : Piece) (Q : Pin → Prop) : Posts :=
  fun l => if l = p then Q else E l

theorem old_install (h : z.okay p.time) (v : l ∈ z.history) :
    install E p Q l = E l :=
  ite_eq_right (fun e => (Nat.lt_irrefl _ (e ▸ h.2 _ v)))

theorem new_local (u : Rows) {a b : Piece} (g : localPair z a b) :
    localPair (z.withPiece u p) a b := by
  obtain ⟨i,v,w,l⟩ := g
  have m (c : Piece) (h : c ∈ archive z i) : c ∈ archive (z.withPiece u p) i := by
    obtain ⟨y,t⟩ := archived.mp h
    exact archived.mpr ⟨List.mem_append_left _ y,t⟩
  exact ⟨i,m _ v,m _ w,l⟩

theorem Wired.register (h : Wired g z E) (b : Ready g (z.withPiece u p) v r)
    (d : z.okay p.time) (e : Joined z.site g.size p Q) :
    Wired g (z.withPiece u p) (install E p Q) := by
  have links : ∀ a ∈ (z.withPiece u p).history,
      Joined z.site g.size a (install E p Q a) := by
    intro a l
    rcases List.mem_append.mp l with y|y
    · rw [old_install d y]
      exact h.links _ y
    rw [List.mem_singleton.mp y]
    simpa [install] using e
  refine ⟨b.valid,b.index,b.legal,links,?_⟩
  intro i j u' v' x
  have m : z.site.Outlets g.size j.time j.path j.row (install E p Q j) := by
    simpa [Joined,x.2.1] using links j v'
  by_cases q : i=p ∨ j=p
  · apply covered b.index m u' v' (b.legal _ u') x
    rcases q with rfl|rfl
    · exact .inl d.1
    exact .inr d.1
  have t : i ∈ z.history := (List.mem_append.mp u').resolve_right
    (fun y => q (.inl (List.mem_singleton.mp y)))
  have o : j ∈ z.history := (List.mem_append.mp v').resolve_right
    (fun y => q (.inr (List.mem_singleton.mp y)))
  rcases h.cover t o x with y|y
  · left
    rw [routed,old_install d o]
    exact y
  exact .inr (new_local _ y)

theorem direct_install (h : z.okay p.time) (u : Rows) (E : Posts) (Q : Pin → Prop)
    (a b : Pin) :
    direct (z.withPiece u p) (install E p Q) a b ↔ direct z E a b ∨ posting p Q a b := by
  simp only [direct,Rack.withPiece,List.mem_append,List.mem_singleton,or_and_right,exists_or,
    exists_eq_left,or_assoc]
  have m : install E p Q p = Q := by simp [install]
  rw [m]
  refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  exact exists_congr fun l => and_congr_right fun q => by rw [old_install h q]

end GMP.Search.Depot

