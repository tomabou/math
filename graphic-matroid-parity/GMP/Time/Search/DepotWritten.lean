import GMP.Time.Search.DepotLines

/-!
# Preserving the complete history of tickets under a geometric split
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

def Present (z : Rack) (l : List Ticket) :=
  ∀ j, line z.site.site j l = cards z j

structure Written (z z' : Rack) (x y : Tickets) : Prop where
  site : z'.site.site = z.site.site
  grow : x.toList <+: y.toList
  prior : ∀ l, Present z (l++x.toList) → Present z' (l++y.toList)
  others : ∀ s j, z.site.site ≠ s → line s j y.toList = line s j x.toList

theorem Written.refl (z : Rack) (x : Tickets) : Written z z x x :=
  ⟨rfl,List.prefix_refl _,fun _ u => u,fun _ _ _ => rfl⟩

theorem Written.trans {l m : Tickets} {u : Rack}
    (p : Written z z' x l) (q : Written z' u l m) :
    Written z u x m :=
  ⟨q.site.trans p.site,p.grow.trans q.grow,fun _ h => q.prior _ (p.prior _ h),
    fun s j n => (q.others s j (p.site ▸ n)).trans (p.others s j n)⟩

theorem Cut.cards (q₀ : Cut g z i w) (m : Canopy.Store) (idx : VEB.Index) (j : ℕ) :
    Depot.cards (settled z i w m idx) j = Depot.cards z j ++
      (if z.site.tree.count ≤ j ∧ j < z.site.tree.count+5 then
        (keep (z.site.expand i w) j (z.entries i)).map (note (z.site.expand i w) j) else []) := by
  rw [Depot.cards,Depot.cards]
  have u : (settled z i w m idx).site = z.site.expand i w := rfl
  by_cases a : z.site.tree.node j
  · rw [q₀.archive_old a,u,Frame.note q₀.adjust.toPrefix a,
      ite_eq_right (fun h => (not_le.mpr a.2) h.1),List.append_nil]
  rw [inactive a,List.map_nil,List.nil_append,u]
  by_cases b : z.site.tree.count ≤ j ∧ j < z.site.tree.count+5
  · have c : z.site.created (z.site.expand i w) j := by
      rw [Site.created_iff q₀.leaf.1]
      exact ⟨j-z.site.tree.count,by omega,by omega⟩
    rw [q₀.archive_new c,ite_eq_left b]
  have p : ¬(settled z i w m idx).site.tree.node j := by
    rw [u]
    intro t
    obtain ⟨d,k,rfl⟩ := (Site.created_iff q₀.leaf.1).mp ⟨t,a⟩
    exact b (by omega)
  rw [inactive p,List.map_nil,ite_eq_right b]

theorem Cut.written (q₀ : Cut g z i w) (m : Canopy.Store) (idx : VEB.Index) (x : Tickets) :
    Written z (settled z i w m idx) x (Depot.copied z i w x) := by
  refine ⟨rfl,issue_prefix ..,?_,?_⟩
  · intro l h j
    rw [q₀.cards,line_append,Depot.copied,line_issue,← List.append_assoc,← line_append]
    change line z.site.site j _ ++ (if z.site.site = z.site.site ∧ _ then _ else _) = _
    rw [h]
    simp
  intro s j n
  rw [Depot.copied,line_issue]
  have t : (z.site.expand i w).site ≠ s := n
  simp [t]

theorem Cuts.written {x' : Tickets} {y₀ y₁ : Batch} (h : Cuts g c z x y₀ z' x' y₁) :
    Written z z' x x' := by
  induction h with
  | nil => exact Written.refl z x
  | step m idx _ e _ _ ih => exact ih.trans (e.written m idx _)

end GMP.Search.Depot

