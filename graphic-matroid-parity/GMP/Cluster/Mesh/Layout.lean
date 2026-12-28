import GMP.Cluster.Mesh.Realize

/-!
# The complete hierarchy interface
-/

namespace GMP.Cluster.Mesh

open GMP.Cluster.Rake GMP.Cluster.Order

variable {N H : ℕ} {f : Shape} {s : Store} {p : Journal}

theorem layout (r : Realized N f s.2.2.1 s)
    (d : Diagram N H f p s.2.2.1) (top : s.2.1 = limit N)
    (inv : Inverse N (rank s.2.2.1) s.2.2.2.1) : Layout s N (limit N) H := by
  have row (i) : node s i = atNode s.2.2.1 i := rfl
  refine ⟨d.tree.nonempty,rfl,top,d.placed.null,?_,?_,fun _ hi => d.range hi,
    ?_,fun _ hi => d.leaf hi,?_,fun _ he => inv.right he,?_,?_,?_,?_⟩
  · exact Prod.ext d.full.1 d.full.2
  · rw [row,d.placed.root]
    exact ⟨rfl,rfl⟩
  · intro i hi
    exact (Nat.le_add_right _ _).trans (d.aligned hi).height
  · intro i big upper
    have vi : Valid (limit N) i := ⟨(Nat.zero_le _).trans_lt big,upper⟩
    have a := d.aligned vi
    have q := d.tree.catalog.fork i big upper
    obtain ⟨l,j,r⟩ := d.split big upper
    constructor <;> simp only [row,a.left,a.right]
    · exact q.left_ok vi
    · exact q.right_ok vi
    · exact l
    · exact j
    exact r
  · intro i pos lt
    obtain ⟨j,gt,mem,own⟩ := d.tree.father pos lt
    have v := (d.tree.internal mem).1
    rw [row,(d.link v pos own).1]
    exact ⟨gt,v.2⟩
  · intro i hi j hj hit
    have a := d.aligned hi
    rw [branchAt,row,a.left,a.right] at hit
    exact d.link hi hj.1 (hit.elim (fun eq => .inl eq.symm) (fun eq => .inr eq.symm))
  · intro i hi x nz
    have a := d.aligned hi
    rw [externalAt,row,a.top,a.low]
    change (p i).band.Witness x ↔ _
    rw [(d.tree.catalog.boundary i hi).equal x nz]
    exact and_congr_right (fun hx => (r.frontier d rfl hi hx).symm)
  intro i hi
  have a := d.aligned hi
  rw [row,a.top,a.low]
  intro eq
  by_contra nonzero
  exact ((d.tree.catalog.boundary i hi).sorted nonzero (eq ▸ nonzero)).ne eq

end GMP.Cluster.Mesh
