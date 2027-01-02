import NR15.Root.Construction

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


open NR53.Skew

structure Stars (K : Matrix I I F) (h : I → I) : Prop where
  form : Alt K
  idem : ∀ i, h (h i) = h i
  arms : ∀ i, ∃ j, h j = h i ∧ j ≠ h i
  inside : ∀ i j, h i = h j → K i j = 0
  fresh : Path.NeutralFree K h id

abbrev Hub (h : I → I) := {i : I // h i = i}
abbrev Arm (h : I → I) := {i : I // h i ≠ i}

variable (g : Stars K h)

def family (g : Stars K h) (f : I → F) : Family F I (Arm h) where
  B := K
  c := f
  J j := biv (axis F j.val) (axis F (h j.val))
  form := g.form
  dir _ := ⟨_,_,rfl⟩

def hubs (g : Stars K h) (f : I → F) : Hubs (family g f) (Hub h) where
  ofAxis i := ⟨h i,g.idem i⟩
  hub j := j.val
  tip j := j.val
  own j := Subtype.ext j.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases a : h i = i
    · exact .inl a.symm
    exact .inr ⟨⟨i,a⟩,rfl⟩
  exists_tip i := by
    obtain ⟨j,v,u⟩ := g.arms i.val
    exact ⟨⟨j,fun e => u (e.symm.trans v)⟩,Subtype.ext (v.trans i.property)⟩
  direction _ := rfl

theorem Stars.neutral (f : I → F) :
    Path.NeutralFree K (hubs g f).ofAxis (hubs g f).hub := by
  intro X q
  apply g.fresh
  intro i t
  obtain ⟨j,b,c,d⟩ := q i t
  exact ⟨j,congrArg Subtype.val b,c,fun k u => d k (Subtype.ext u)⟩

theorem Stars.noInside (f : I → F) : (hubs g f).NoInside K :=
  fun _ _ t => g.inside _ _ (congrArg Subtype.val t)

include g
theorem Stars.split (a : ¬Single h) (p : ∀ i, ¬Off K (h i)) :
    ∃ S, Proper h K S := by
  unfold Single at a
  push Not at a
  obtain ⟨i,j,m⟩ := a
  let q := hubs g 0
  have b : q.ofAxis i ≠ q.ofAxis j := fun y => m (congrArg Subtype.val y)
  obtain ⟨D,t,n,w⟩ := Path.divide (R:=q) (g.neutral _) (g.noInside _) b
  rcases w with w|⟨u,_,z⟩
  · let S := Path.region q.ofAxis D
    obtain ⟨u,y⟩ := t
    refine ⟨S,⟨q.hub u,mem_filter.mpr ⟨mem_univ _,by rw [q.own]; exact y⟩⟩,?_,?_,w⟩
    · intro e
      apply n
      apply eq_univ_of_forall
      intro v
      have c := (mem_filter.mp (show q.hub v ∈ S from e.symm ▸ mem_univ _)).2
      rwa [q.own] at c
    intro r a s t
    exact mem_filter.mpr ⟨mem_univ _,(show q.ofAxis s = q.ofAxis r from Subtype.ext t).symm ▸
      (mem_filter.mp a).2⟩
  apply False.elim (p u _)
  intro j
  rw [g.form.entry,u.property]
  exact neg_eq_zero.mpr (z j)

end NR15.Root.DNS.Spine

