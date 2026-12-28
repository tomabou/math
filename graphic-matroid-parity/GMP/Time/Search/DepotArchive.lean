import GMP.Time.Search.DepotRoot

/-!
# A canonical immutable list of all slots in each retired or live graph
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def belongs (a : Site) (i : ℕ) (p : Piece) :=
  a.tree.node i ∧ stays a i p ∧
  (a.tree.base i = 0 ∨ p.time < a.tree.birth (a.tree.base i))

noncomputable def archive (z : Rack) (i : ℕ) :=
  z.history.filter (fun p => decide (belongs z.site i p))

theorem archived : p ∈ archive z i ↔ p ∈ z.history ∧ belongs z.site i p := by
  simp [archive]

theorem inactive (n : ¬z.site.tree.node i) : archive z i = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact fun _ h => n (archived.mp h).2.1

theorem current (n : z.site.tree.leaf i) : archive z i = z.entries i := by
  simp [archive,Rack.entries,keep,belongs,n.1,n.2]

theorem belongs_now (w : a.tree.Proper) (h : a.Current p.time) :
    belongs a i p ↔ a.tree.leaf i ∧ stays a i p := by
  constructor
  · rintro ⟨u,v,y⟩
    refine ⟨⟨u,y.resolve_right ?_⟩,v⟩
    intro d
    by_cases k : a.tree.base i = 0
    · rw [k,Canopy.Tree.birth,w.zero] at d
      exact Nat.not_lt_zero _ d
    exact (not_lt.mpr (h _ (w.child u (Nat.pos_of_ne_zero k) (Nat.zero_lt_succ 4)).1)) d
  rintro ⟨u,v⟩
  exact ⟨u.1,v,.inl u.2⟩

theorem fresh_archive (w : z.site.tree.Proper) (h : z.site.Current p.time) (u : Rows) (i : ℕ) :
    archive (z.withPiece u p) i =
      archive z i ++ (if z.site.tree.leaf i then keep z.site i [p] else []) := by
  change List.filter (fun t => decide (belongs z.site i t)) (z.history++[p]) = _
  simp only [archive,List.filter_append,List.filter_cons,
    decide_eq_true_eq,List.filter_nil,keep_one]
  rw [belongs_now w h]
  by_cases b : z.site.tree.leaf i <;> simp [b]

namespace Cut

variable (h : Cut g z i w)
include h

theorem old (n : z.site.tree.node j) (l : p ∈ z.history) :
    belongs (z.site.expand i w) j p ↔ belongs z.site j p := by
  rw [belongs,belongs,Frame.stays h.adjust.toPrefix n,
    and_iff_right (h.adjust.node n),and_iff_right n]
  by_cases y : i = j
  · subst j
    have e : (z.site.expand i w).tree.base i = z.site.tree.count :=
      Canopy.Tree.base_split n.2
    have y := Site.created_birth h.leaf.1 (h.child (Nat.zero_lt_succ 4))
    rw [Nat.add_zero] at y
    rw [e,y,h.leaf.2]
    simp [h.now.2 p l]
  have e : (z.site.expand i w).tree.base j = z.site.tree.base j :=
    Canopy.Tree.base_old n.2 y
  rw [e]
  by_cases k : z.site.tree.base j = 0
  · simp [k]
  have b := h.tile.proper.bound j n (Nat.pos_of_ne_zero k)
  rw [h.adjust.birth _ (by omega : z.site.tree.base j < z.site.tree.count)]

theorem archive_old (n : z.site.tree.node j) (m : Canopy.Store) (b : VEB.Index) :
    archive (settled z i w m b) j = archive z j := by
  refine List.filter_congr fun p u => ?_
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact h.old n u

theorem archive_new (l : z.site.created (z.site.expand i w) j)
    (m : Canopy.Store) (b : VEB.Index) :
    archive (settled z i w m b) j = keep (z.site.expand i w) j (z.entries i) := by
  rw [current (z:=settled z i w m b) (h.adjust.child_leaf _ l),h.copied l]
  rfl

end Cut

end GMP.Search.Depot

