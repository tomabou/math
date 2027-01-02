import NR15.Root.GateGroup

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


def UnitStar (h : I → I) (i : I) (S : Finset I) := h i = i ∧ ∀ j, j ∈ S ↔ h j = i

theorem UnitStar.mem (a : UnitStar h i S) : i ∈ S := (a.2 i).mpr a.1

theorem UnitStar.subset (a : UnitStar h i S) (v : Path.Choice h id Q) (m : (Q ∩ S).Nonempty) :
    ∃ j ∈ S, j ≠ i ∧ Q ∩ S = {i,j} := by
  obtain ⟨b,t⟩ := m
  obtain ⟨j,q,u,d⟩ := v _ (mem_inter.mp t).1
  have e := (a.2 _).mp (mem_inter.mp t).2
  rw [e] at q u d
  refine ⟨j,(a.2 j).mpr q,u,?_⟩
  ext k
  rw [mem_inter,mem_insert,mem_singleton,a.2]
  constructor
  · exact fun y => (d _ y.2).mp y.1
  intro w
  have l : h k = i := by
    rcases w with rfl|rfl
    · exact a.1
    exact q
  exact ⟨(d _ l).mpr w,l⟩

theorem UnitStar.barrier (u : UnitStar h i S) (s : DNS.Spine.Stars K h) :
    Barrier K h S {axis F i} := by
  obtain ⟨j,b,d⟩ := s.arms i
  rw [u.1] at b d
  refine ⟨fun _ p => Set.mem_singleton_iff.mp p |>.symm ▸ on_axis u.mem,
    ⟨axis F j,on_axis ((u.2 j).mpr b),?_,?_⟩,?_⟩
  · exact fun p => (one_ne_zero : (1:F) ≠ 0) (by simpa [axis] using congrFun p j)
  · rintro _ rfl
    simp [axis,d]
  intro Q v m
  obtain ⟨j,q,w,e⟩ := u.subset v m
  rw [e]
  refine ⟨_,Set.mem_singleton _,⟨on_axis (mem_insert_self ..),?_⟩,?_⟩
  · intro k n
    rw [mulVec, dot_axis]
    rcases mem_insert.mp n with rfl|p
    · exact s.inside _ _ rfl
    rw [mem_singleton.mp p]
    exact s.inside _ _ (((u.2 j).mp q).trans u.1.symm)
  exact fun p => (one_ne_zero : (1:F) ≠ 0) (by simpa [axis] using congrFun p i)

def Second (K : Matrix I I F) (S : Finset I) (i : I) (M : List (Gate I F)) :=
  (∀ v ∈ M, v.1 = axis F i) ∧
  (∀ j ∈ S, j ≠ i → (axis F i,K j) ∈ M)

theorem Second.group (u : UnitStar h i S) (s : DNS.Spine.Stars K h)
    (v : Second K S i M) : Group K h S {axis F i} M := by
  refine ⟨u.barrier s,fun _ t => v.1 _ t,?_,?_⟩
  · rintro a _ rfl n w m
    exact ⟨w,m,rfl,by rwa [v.1 _ m]⟩
  intro z a t j m
  by_cases d : j = i
  · subst j
    have l := a _ (Set.mem_singleton _)
    rwa [axis_dot] at l
  exact t _ (v.2 _ m d)

end NR15.Root.Flag
