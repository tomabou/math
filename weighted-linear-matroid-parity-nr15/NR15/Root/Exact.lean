import NR15.Root.AllLabels

/-! Induct on the total recorded depth of the actual cabinet, preserving
the labels of all possible competitors at the same time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical

variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L}

variable (a : Data A τ f pay R p s h P T)
include a

theorem lift (z : Layer R p s h P)
    {q : z.Tops → Tagged F (Fin n) L}
    (b : Exact A τ f pay z.hubs z.pile z.parts (z.boss ⁻¹' T) q) :
    Exact A τ f pay R h P T (restore z.split q z.boss P) := by
  refine ⟨a.lift z b.toLabeled,?_,?_⟩
  · intro k g J v
    let Y := {i | z.boss i = k}
    have sub : Y ⊆ z.boss ⁻¹' T := by
      intro i hi
      change z.boss i ∈ T
      exact (show z.boss i = k from hi).symm ▸ g
    have own : ∀ j ∈ J, pos z.hubs τ f j ∈ Y := fun j hj =>
      (z.belongs _).trans (v _ hj)
    obtain ⟨w,x,d,y,u⟩ := b.all.union sub J own
    have raw : Raw (grouped z.parts z.boss k) w x := by
      rw [← b.forgetful]
      exact ⟨d,y,u.join⟩
    obtain ⟨e,t,v⟩ := (z.backed k w _).mpr ⟨x,raw,rfl⟩
    exact ⟨w,_,e,t,v,x,⟨d,y,u⟩,rfl⟩
  intro J Z w d x y flat sep use reg
  have v := stable z a.saved a.depth flat
  have placed (k) : Located (forget (q k)) {i | R.ofAxis i = z.boss k} := by
    rw [congrFun b.forgetful k]
    intro w c x y r
    exact ((z.loaded k).place r).more
      (fun i h => (z.belongs i).symm.trans (congrArg z.boss h))
  have m (k) : Located (grouped (fun i => forget (q i)) z.boss k)
      {i | R.ofAxis i = k} := by
    intro w d x y t
    exact t.place (fun l i _ _ _ _ h => (placed l h).more (fun _ e => Eq.trans e i))
  have takes : Takes (Use q (z.boss ⁻¹' T)) (Use (restore z.split q z.boss P) T)
      z.split.send :=
    Takes.group (fun _ => tracing_takes) m z.split.separates
  obtain ⟨r,⟨_,_,e⟩,rfl⟩ := takes use
  have c : OnAxes Set.univ r :=
    e.join.place (fun i _ _ _ _ _ t => (placed i t).more (Set.subset_univ _))
  rw [z.split.vacuum v.2 c]
  exact b.converse v.1 sep e reg

theorem exact_labels [Fintype U] :
    ∃ Q, Exact A τ f pay R h P T Q := by
  generalize y : mass h = m
  induction m using Nat.strong_induction_on generalizing U H p h with
  | h m ih =>
  by_cases b : ∀ i, (h i).2.1 = 0
  · exact ⟨_,flat a b⟩
  obtain ⟨z⟩ := layer a.saved a.odd
  obtain ⟨q,t⟩ := ih _ ((decrease z a.saved a.depth (not_forall.mp b)).trans_eq y)
    (a.lower z) rfl
  exact ⟨_,lift a z t⟩

end NR15.Root.Tags
