import GMP.Cluster.Mesh.Ports

/-!
# The fundamental cut and boundary tests on stored ranks
-/

namespace GMP.Cluster.Mesh

open GMP.Cluster.Rake GMP.Cluster.Order

structure Realized (N : ℕ) (f : Shape) (m : Table) (s : Store) : Prop where
  base : Base N f
  perm : Permutes N (rank m)
  zero : rank m 0 = 0
  null : cut s 0 = (0,0)
  sides : ∀ i, Valid N i → cut s (rank m i) = (i+1,(f (i+1)).past)
  links : ∀ x, Valid (N+1) x → (Cluster.links s x).1 = relabel (rank m) (ports f x)

variable {N H x e i : ℕ} {f : Shape} {m : Table} {s : Store} {p : Journal}

theorem Realized.contact (r : Realized N f m s) (hx : Valid (N+1) x) (he : Valid N e) :
    touches s x (rank m e) ↔ Rake.contact f e x := by
  change member (Cluster.links s x).1 (rank m e) ↔ _
  rw [r.links _ hx,(ports_ok r.base hx).member_iff r.perm r.zero he,ports_iff r.base hx he]

theorem Realized.good (r : Realized N f m s) (hx : Valid (N+1) x) :
    Good N (Cluster.links s x).1 := by
  rw [r.links _ hx]
  exact (ports_ok r.base hx).relabel r.perm r.zero

theorem Realized.graph (r : Realized N f m s) : Incidence s N := by
  refine ⟨r.null,?_,fun _ hx => (r.good hx).start,
    fun _ hx _ hit => (r.good hx).bound hit,fun _ hx => (r.good hx).distinct,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := r.perm.onto e he
    rw [r.sides i hi]
    have pos := hi.1
    simp only [inside]
    omega
  intro e he
  obtain ⟨i,hi,rfl⟩ := r.perm.onto e he
  obtain ⟨hp,lt,_⟩ := r.base.rise hi
  refine ⟨i+1,(f (i+1)).parent,dest hi,hp,lt.ne',fun _ hx => r.contact hx hi,?_⟩
  intro j hj
  obtain ⟨z,hz,rfl⟩ := r.perm.onto j hj
  rw [(path_spec ..).1,r.sides z hz,r.base.single (dest hz) (dest hi)
    (Nat.succ_lt_succ hi.1),Nat.succ_inj]
  exact ⟨congrArg _,r.perm.injective hz hi⟩

theorem Realized.frontier (r : Realized N f m s) (d : Diagram N H f p m)
    (same : s.2.2.1 = m) (hi : Valid (limit N) i) (hx : Valid (N+1) x) :
    Boundary s N i x ↔ Rake.frontier N f (p i).band.region x := by
  have row : node s i = atNode m i := by rw [← same]; rfl
  have eq (e) (he : Valid N e) :
      owns s i (rank m e) ↔ e ∈ (p i).band.region := by
    rw [owns,row,d.owns_iff hi he]
  constructor
  · rintro ⟨⟨u,hu,u₁,u₂⟩,⟨v,hv,v₁,v₂⟩⟩
    obtain ⟨a,ha,rfl⟩ := r.perm.onto u hu
    obtain ⟨b,hb,rfl⟩ := r.perm.onto v hv
    exact ⟨⟨a,ha,(r.contact hx ha).mp u₁,(eq a ha).mp u₂⟩,
      ⟨b,hb,(r.contact hx hb).mp v₁,mt (eq b hb).mpr v₂⟩⟩
  rintro ⟨⟨a,ha,u₁,u₂⟩,⟨b,hb,v₁,v₂⟩⟩
  exact ⟨⟨_,r.perm.maps a ha,(r.contact hx ha).mpr u₁,(eq a ha).mpr u₂⟩,
    ⟨_,r.perm.maps b hb,(r.contact hx hb).mpr v₁,mt (eq b hb).mp v₂⟩⟩

end GMP.Cluster.Mesh
