import NR15.Root.Origin

/-! A nontrivial rank-one or isolated-hub star split. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Classical
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {T : Finset U}
  {k l : H} {i j : I} {x y : I → F}

variable [Fintype H] [DecidableEq H]

def region (L : I → H) (S : Finset H) := univ.filter (fun i => L i ∈ S)
def Exposed (K : Matrix I I F) (L : I → H) (h : H → I) (S : Finset H) :=
  RankOne K (region L S) (region L S)ᶜ ∨
    ∃ k, S = {k} ∧ ∀ i, K (h k) i = 0

def group (E : R.Resolution) (l : H) := univ.filter (E.together l)

theorem selected (n : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B)
    (src : D.c = D.B (R.hub k)) (nonzero : D.c ≠ 0) (E : R.Resolution) :
    ∃ S : Finset H, S.Nonempty ∧ k ∉ S ∧ Exposed D.B R.ofAxis R.hub S := by
  obtain ⟨G,h,c⟩ := heads E
  have a : G.Nonempty := by
    obtain ⟨i,b⟩ := Function.ne_iff.mp nonzero
    obtain ⟨l,t,_⟩ := c _ (fun e => b (E.initial i e))
    exact ⟨l,t⟩
  obtain ⟨l,t,w⟩ := h.first n q a
  have good := h.bright _ t
  have off (j) (m : j ∉ scope E l) (x) (u : space E l x) : D.B j ⬝ᵥ x = 0 := by
    by_cases d : E.dark (R.ofAxis j)
    · exact dark d good u
    obtain ⟨p,b,r⟩ := c _ d
    by_contra e
    have ne : l ≠ p := fun v => m (mem_scope.mpr (v.symm ▸ r))
    exact w _ b ⟨ne,j,mem_scope.mpr r,x,u,e⟩
  have self : l ∈ group E l := mem_filter.mpr ⟨mem_univ _,E.eqv.refl l⟩
  refine ⟨group E l,⟨_,self⟩,?_,?_⟩
  · intro e
    have p := origin n src E
    exact good ((E.singleton (E.eqv.symm (mem_filter.mp e).2) (E.inactive p)) ▸ p)
  by_cases full : E.full l
  · left
    have u : region R.ofAxis (group E l) = scope E l := by
      ext; simp [region,group]
    rw [u]
    exact rankone (c:=E.row l) (fun j e x g => off j (mem_compl.mp e) _
      (by rw [space,ite_eq_left full]; exact g))
  right
  refine ⟨l,?_,?_⟩
  · ext i
    exact ⟨fun e => mem_singleton.mpr (E.singleton (mem_filter.mp e).2 full).symm,
      fun e => (mem_singleton.mp e).symm ▸ self⟩
  intro j
  by_cases v : j ∈ scope E l
  · exact q _ _ ((R.own l).trans (E.singleton (mem_scope.mp v) full))
  have b := off _ v (axis F (R.hub l)) (by rw [space,ite_eq_right full]; exact lone_axis _)
  rw [dot_axis] at b
  rw [D.form.entry,b,neg_zero]

theorem divide (n : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B)
    (a : k ≠ l) :
    ∃ S : Finset H, S.Nonempty ∧ S ≠ univ ∧ Exposed D.B R.ofAxis R.hub S := by
  by_cases m : D.B (R.hub k) = 0
  · exact ⟨{k},singleton_nonempty _,fun t =>
      a (mem_singleton.mp (t.symm ▸ mem_univ l : l ∈ ({k} : Finset H))).symm,
      Or.inr ⟨k,rfl,fun i => congrFun m i⟩⟩
  let F' := R.inputRow (D.B (R.hub k))
  obtain ⟨E⟩ := F'.shared_pivot
  obtain ⟨S,e,h,b⟩ := selected (R:=F') (k:=k) n q rfl m E
  exact ⟨S,e,fun t => h (t.symm ▸ mem_univ k),b⟩

end NR15.Root.Path
