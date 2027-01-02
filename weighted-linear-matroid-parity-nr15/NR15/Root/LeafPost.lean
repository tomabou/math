import NR15.Root.FullPost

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
  {f g c a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


def rowArm (F : Type) [Field F] (i j : I) : Item I (Gate I F) :=
  ((axis F i,axis F j),{i,j})
def Ranked (h : I → I) (ρ : I → ℕ) := ∀ i, ρ (h i) ≤ ρ i

structure Arms (h : I → I) (ρ : I → ℕ) (S : Finset I) (i : I) (u : List I) : Prop where
  star : UnitStar h i S
  all : ∀ j, j ∈ u ↔ j ∈ S ∧ j ≠ i
  order : u.Pairwise (fun j k => ρ k ≤ ρ j ∧ j ≠ k)
  rank : Ranked h ρ

theorem emits_axis (K : Matrix I I F) (j : I) : emits K (axis F j) = K j := by
  ext i
  change Kᵀ i ⬝ᵥ axis F j = _
  rw [dot_axis]; rfl

variable {u : List I} (d : Arms h ρ S i u)
include d

theorem Arms.closed : DNS.AllOrNone h S := fun j m k t =>
  (d.star.2 k).mpr (t.trans ((d.star.2 j).mp m))

theorem Arms.position (j : I) (v : j ∈ u) :
    Live h S {i,j} := by
  obtain ⟨y,e⟩ := (d.all j).mp v
  exact ⟨insert_subset d.star.mem (singleton_subset_iff.mpr y),
    Path.one_choice d.star.1 ((d.star.2 j).mp y) e,⟨i,mem_insert_self ..⟩⟩

theorem Arms.list : (u.map (rowArm F i)).Pairwise (fun a b => ¬ Weak h ρ a.2 b.2) := by
  rw [List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro a b c y p
  have y₁ := (d.all _).mp (List.getElem_mem c)
  obtain ⟨v,g⟩ := List.pairwise_iff_getElem.mp d.order a b c y p
  intro w
  have r := w _ (mem_insert_of_mem (mem_singleton_self u[a]))
  have t := d.rank u[a]
  rw [(d.star.2 _).mp y₁.1] at t
  simp [rowArm,y₁.2,g] at r
  grind

theorem Arms.daily : Offers K h ρ S (Flag.all (u.map (rowArm F i))) (u.map (rowArm F i)) := by
  apply Offers.exact _ d.list
  rintro _ m
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp m
  exact d.position j b

theorem Arms.second : Second K S i (traces K (u.map (rowArm F i))) := by
  constructor
  · intro v m
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp j
    rfl
  intro j m n
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,(d.all j).mpr ⟨m,n⟩,rfl⟩,
    by simp [sent,rowArm,emits_axis]⟩

theorem Arms.post (z : DNS.Spine.Stars K h) (b : Disjoint S T)
    (r : ∀ k ∈ T, K k i = 0) :
    Post K h ρ S T (Flag.all (u.map (rowArm F i))) (u.map (rowArm F i)) {axis F i} := by
  have q := d.second (K:=K)
  refine ⟨d.closed,d.daily,through (d.daily (K:=K)).legal ?_,
    fun _ m _ v => .inl ((q.1 _ m).trans (q.1 _ v).symm),
    q.group d.star z,?_⟩
  · intro X x Y y f g
    obtain ⟨j,m,e,t⟩ := d.star.subset x.2.1 (by rw [inter_eq_left.mpr x.1]; exact x.2.2)
    rw [inter_eq_left.mpr x.1] at t
    have p (u : I) (s : u ∈ S) (w : u ≠ i) :
        Hit K ({i,u} ∪ Y) f g ↔ Hit K Y (K u) (row f g (axis F i)) :=
      pair_through z.form (z.inside _ _ (d.star.1.trans ((d.star.2 _).mp s).symm))
        w.symm (fun _ n => r _ (y.1 n)) (b.mono (d.position _ ((d.all _).mpr ⟨s,w⟩)).1 y.1)
        (flat_choice z (d.position _ ((d.all _).mpr ⟨s,w⟩)).2.1 ⟨i,mem_insert_self ..⟩)
        (flat_choice z y.2.1 y.2.2)
    constructor
    · intro a
      rw [t,p _ m e] at a
      refine ⟨(axis F i,axis F j),List.mem_map.mpr ⟨j,(d.all _).mpr ⟨m,e⟩,by rw [t]; rfl⟩,?_⟩
      rwa [emits_axis]
    rintro ⟨v,s,y'⟩
    obtain ⟨w,b,j'⟩ := List.mem_map.mp s
    have r₁ := (d.all _).mp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j'
    rwa [p _ r₁.1 r₁.2,← emits_axis K]
  rintro _ rfl k m
  rw [dot_axis]; exact r _ m

end NR15.Root.Flag
