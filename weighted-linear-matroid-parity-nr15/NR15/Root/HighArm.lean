import NR15.Root.HeavyStar

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


open DNS.Spine DNS
variable {u a' b' : List I}

def Prior (K : Matrix I I F) (h : I → I) (f g : I → F) (u : List I) :=
  ∀ j ∈ u, ∀ X, Path.Choice h id X → j ∈ X → ¬ Hit K X f g

theorem Arms.select (m : Arms h ρ T i u) (q : Path.Choice h id Q)
    (e : j ∈ Q) (w : j ∈ u) : Q ∩ T = {i,j} := by
  obtain ⟨t,n⟩ := (m.all _).mp w
  obtain ⟨l,y,z,b⟩ := m.star.subset q ⟨j,mem_inter.mpr ⟨e,t⟩⟩
  have o : j ∈ Q ∩ T := mem_inter.mpr ⟨e,t⟩
  rw [b,mem_insert,mem_singleton] at o
  exact (o.resolve_left n).symm ▸ b

theorem Front.earlier (s : Stars K h) (d : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (m : Arms h ρ T i u) (v : S ∪ T ∪ U = univ)
    (z : Denied K h f g U) (sub : a' ⊆ u)
    (e : Fail (Flag.test f g) (zip fold Uₚ (a'.map (rowArm F i)))) :
    Prior K h f g a' := by
  intro j y X q b t
  have p := sub y
  have k := z.subset v q t
  rw [union_cut k,m.select q b p] at t
  have w := m.position j p
  obtain ⟨M,r,o⟩ := (d.lane.act _ inter_subset_right (restrict_choice d.lane.area q)
    _ ⟨w.1.trans subset_union_left,w.2⟩ _ _).mp t
  have l := pair_hit s.form (s.inside i j (m.star.1.trans
    ((m.star.2 _).mp ((m.all _).mp p).1).symm)) ((m.all _).mp p).2.symm |>.mp o
  have a := (blend_tail I F).1 _ (testing f g) (rowArm F i j).1
  apply d.lane.order.failed _ a (zip_lost e _ (List.mem_map.mpr ⟨j,y,rfl⟩)) _
  exact ⟨_,r,by rw [applyR,Flag.test,fold_eq]; exact l⟩

/-- What is needed across heavy-arm changes. When the comparison on
j is reached, no higher arm occurs in an admissible answer. -/
theorem Front.marked (s : Stars K h) (d : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (m : Arms h ρ T i u) (v : S ∪ T ∪ U = univ)
    (post : Post K h ρ T U (Flag.all (u.map (rowArm F i))) (u.map (rowArm F i)) {axis F i})
    (z : Denied K h f g U) (pos : u = a' ++ j :: b')
    (e : Fail (Flag.test f g) (zip fold Uₚ (a'.map (rowArm F i))))
    {w : Item I (PathList I F)}
    (r : Flagged (applyR fold (Flag.test f g) (rowArm F i j).1) Uₚ Vₚ w) :
    Prior K h f g a' ∧ j ∈ w.2 ∪ {i,j} ∧ Top K h ρ f g (w.2 ∪ {i,j}) := by
  have ua : a' ⊆ u := pos.symm ▸ (List.subset_append_left _ _)
  refine ⟨d.earlier s m v z ua e,
    mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),?_⟩
  have gate : Flagged (Flag.test f g)
      (zip fold Uₚ (u.map (rowArm F i)))
      (zip fold Uₚ (a'.map (rowArm F i)) ++ Vₚ.map (join fold (rowArm F i j)))
      (join fold (rowArm F i j) w) := by
    obtain ⟨⟨D,p⟩,y,q⟩ := r
    refine ⟨⟨D.map (join fold (rowArm F i j)) ++ zip fold Uₚ (b'.map (rowArm F i)),?_⟩,?_,q⟩
    · rw [pos,List.map_append,List.map_cons,zip,List.flatMap_append,List.flatMap_cons]
      simp [zip,p]
    intro a u
    rcases List.mem_append.mp u with u|u
    · exact e _ u
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp u
    exact y _ t
  obtain ⟨t,w,k⟩ := d.win post (fun _ _ _ => m.last s) gate
  refine ⟨t.2.1,t.2.2.mono inter_subset_left,w,?_⟩
  intro X l m' n
  exact (k _ ⟨z.subset v l n,l,weak_hits m.closed m' t.2.2⟩ m' n).symm

end NR15.Root.Flag
