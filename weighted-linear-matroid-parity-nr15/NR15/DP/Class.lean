import NR15.DP.Residual

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


/-- A live subtable. The rows in R \ V are sources. -/
structure Open (R V : Finset ℕ) (A : Columns F) : Prop where
  sub : V ⊆ R
  dag : Triangle R V A
  live : Alive R V A
  first : Ordered R V

theorem Miss.trans (u : Miss R V A a b) (g : Open R V A)
    (w : Present R b) (v : Miss R V A b c) : Miss R V A a c := by
  obtain ⟨C,x,y⟩ := u
  obtain ⟨D,z,t⟩ := v
  obtain ⟨U,l,r,_⟩ := Cut.merge g.dag g.live w y z
  exact ⟨U,x.up l,t.up r⟩

theorem Miss.refl (R V) (A : Columns F) (a) : Miss R V A a a :=
  ⟨.single V R A a,Cut.single_tag ..,Cut.single_tag ..⟩

def fiber (R V : Finset ℕ) (A : Columns F) (a : Col F) : Finset ℕ := by
  classical
  exact V.filter fun i => Miss R V A a (A i)

theorem mem_fiber : i ∈ fiber R V A a ↔ i ∈ V ∧ Miss R V A a (A i) := by
  classical
  exact mem_filter

theorem fiber_sub : fiber R V A a ⊆ V := fun _i hi => (mem_fiber.mp hi).1

theorem Miss.same (h : Miss R V A a b) (g : Open R V A)
    (u : Present R a) (v : Present R b) : fiber R V A a = fiber R V A b := by
  ext i
  simp only [mem_fiber]
  exact and_congr_right fun _ => ⟨h.swap.trans g u,h.trans g v⟩

theorem fib_cut (g : Open R V A) (u : Present R a) :
    ∃ C : Cut V R A, C.part = fiber R V A a ∧ C.Tag a := by
  suffices ∀ t ⊆ fiber R V A a, ∃ C : Cut V R A, t ⊆ C.part ∧ C.Tag a by
    obtain ⟨C,h,w⟩ := this _ (Subset.refl _)
    exact ⟨C,Subset.antisymm (fun i hi =>
      mem_fiber.mpr ⟨C.sub hi,C,w,C.member hi⟩) h,w⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨.single ..,empty_subset _,Cut.single_tag ..⟩
  | @insert i t _ ih =>
    intro ht
    obtain ⟨B,sub,k⟩ := ih ((subset_insert ..).trans ht)
    obtain ⟨hi,C,r,s⟩ := mem_fiber.mp (ht (mem_insert_self _ _))
    obtain ⟨D,l,e⟩ := C.add hi (g.sub hi) s
    obtain ⟨U,m,n,_⟩ := Cut.merge g.dag g.live u k (r.up l)
    exact ⟨U,insert_subset (n.1 (by rw [e]; exact mem_insert_self ..)) (sub.trans m.1),k.up m⟩

noncomputable def Open.fullCut (g : Open R V A) (u : Present R a) : Cut V R A :=
  (fib_cut g u).choose

theorem Open.part (g : Open R V A) (u : Present R a) :
    (g.fullCut u).part = fiber R V A a := (fib_cut g u).choose_spec.1

theorem Open.tag (g : Open R V A) (u : Present R a) :
    (g.fullCut u).Tag a := (fib_cut g u).choose_spec.2

theorem Open.full_tag (g : Open R V A) (u : Present R a) :
    (g.fullCut u).Tag b ↔ Miss R V A a b := by
  refine ⟨fun e => ⟨_,g.tag u,e⟩,?_⟩
  rintro ⟨C,v,w⟩
  let D := g.fullCut u
  obtain ⟨U,l,r,e⟩ := Cut.merge g.dag g.live u v (g.tag u)
  have h : U.part = D.part := by
    rw [e,union_eq_right.mpr (show C.part ⊆ D.part from ?_)]
    rw [show D.part = _ from g.part u]
    exact fun i hi => mem_fiber.mpr ⟨C.sub hi,C,v,C.member hi⟩
  -- Equality of supports pins the projective line.
  have outside : ∃ i ∈ R, i ∉ D.part ∧ D.out i ≠ 0 := by
    by_cases q : D.part.Nonempty
    · obtain ⟨j,hj,m⟩ := exists_min_image D.part id q
      obtain ⟨i,hi,v⟩ := g.live _ (D.sub hj)
      have ni : i ∉ D.part := fun p => v (g.dag _ (D.sub hj) _ hi (m i p))
      exact ⟨i,hi,ni,fun z => v (by rw [D.rank _ hj i hi ni,z,mul_zero])⟩
    obtain ⟨i,hi,v⟩ := id u
    have ni : i ∉ D.part := fun p => q ⟨_,p⟩
    obtain ⟨t,x⟩ := g.tag u
    exact ⟨i,hi,ni,fun z => v (by rw [x i hi ni,show (g.fullCut u).out i = _ from z,mul_zero])⟩
  obtain ⟨i,hi,ni,v⟩ := outside
  obtain ⟨s,w'⟩ := r.2
  have ns : s ≠ 0 := fun z => v (by
    rw [show D.out i = _ from w' i hi (by rwa [h]),z,zero_mul])
  have e : D.Tag U.out := ⟨_,by
    have y := w'.inv ns
    rw [h] at y
    exact y⟩
  exact (w.up l).up ⟨h.subset,e⟩


end NR15.DP
