import NR53.DrainPacking
import NR15.Root.Output

/-! Strengthen the NR53 tag relation. All subsets of each real
part have a raw response, even when their equality response is
zero. The scalar on *any* such tagged choice detects the requested
original principal minor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical

section
variable {F I L H : Type} [Field F] [DecidableEq L] {Q : H → Tagged F I L}
  {owner : L → H} {T Y : Set H}

def All (Q : H → Tagged F I L) (owner : L → H) (T : Set H) :=
  ∀ k ∈ T, ∀ J : Finset L, (∀ i ∈ J, owner i = k) → ∃ w x, Raw (Q k J) w x

theorem All.union (all : All Q owner T) (sub : Y ⊆ T) (J : Finset L)
    (own : ∀ i ∈ J, owner i ∈ Y) :
    ∃ w x, Raw (Use Q Y J) w x := by
  induction J using Finset.strongInductionOn generalizing Y with
  | _ J ih =>
    by_cases emp : J = ∅
    · subst J
      exact ⟨0,1,0,1,.empty Y⟩
    obtain ⟨i,ij⟩ := nonempty_iff_ne_empty.mpr emp
    let k := owner i
    let A := J.filter fun j => owner j = k
    have jA : i ∈ A := mem_filter.mpr ⟨ij,rfl⟩
    have m := own i ij
    obtain ⟨w,x,b,y,u⟩ := all k (sub m) A (fun j hj => (mem_filter.mp hj).2)
    have s : J \ A ⊂ J := ⟨sdiff_subset,fun l => (mem_sdiff.mp (l ij)).2 jA⟩
    have left : ∀ j ∈ J \ A, owner j ∈ Y \ {k} := by
      intro j hj
      obtain ⟨jp,jn⟩ := mem_sdiff.mp hj
      exact ⟨own j jp,fun e => jn (mem_filter.mpr ⟨jp,e⟩)⟩
    obtain ⟨v,z,c,t,g⟩ := ih (J \ A) s (Set.sdiff_subset.trans sub) left
    have step := Use.take m u g
    rw [union_sdiff_of_subset (filter_subset _ _)] at step
    exact ⟨_,_,_,_,step⟩
end

variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L}

structure Exact (A : Matrix (Fin n) (Fin n) F) (τ : Reprice.Task K n) (f : L → K)
    (pay : L → ℤ) (R : Hubs D H) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (T : Set H) (Q : H → Tagged F (Fin n) L) : Prop
    extends Labeled A τ f pay R h P T Q where
  all : All Q (pos R τ f) T
  converse : ∀ {J Z w b x y}, (∀ i ∈ Z, (h i).2.1 = 0) →
    (∀ i ∈ Z, ∀ j ∈ J, τ.name i ≠ f j) → Use Q T J w b x y →
    NonsingularOn A (scope τ f J Z) → vac ((matrixForm D.form).C (fixedAxes F Z * x)) ≠ 0

variable (a : Data A τ f pay R p s h P T)
include a

theorem flat_all (b : ∀ i, (h i).2.1 = 0) :
    All (leafTags R τ f p s) (pos R τ f) T := by
  intro k tk J w
  by_cases emp : J = ∅
  · subst J
    exact ⟨0,1,0,1,(a.book b).blank _ tk⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨j,e,_,r⟩ := a.initial b k tk
  have x : pos R τ f j = k := (tip_tag _).symm.trans e
  have same (l) (u : l ∈ J) : l = j := a.pos_inj b ((w _ u).trans x.symm)
  have set : J = {j} := by
    ext l
    rw [mem_singleton]
    exact ⟨same _,fun q => q.symm ▸ ((same i hi) ▸ hi : j ∈ J)⟩
  rw [set,r]
  let y := R.tip (tipAt R τ f j)
  have own : R.ofAxis y = k := e
  have ne : y ≠ R.hub k := by rw [← e]; exact R.diff _
  exact ⟨_,_,_,_,.inr ⟨rfl,y,own,ne,rfl,rfl,rfl,rfl⟩⟩

theorem flat [Fintype U] (b : ∀ i, (h i).2.1 = 0) :
    Exact A τ f pay R h P T (leafTags R τ f p s) := by
  refine ⟨⟨a.forget_leafTags b,a.book b,fun _ => a.test_flat b (a.initial b)⟩,flat_all a b,?_⟩
  intro J Z w c x y _ sep u v
  obtain ⟨l,m,_,rfl,q⟩ := u.word (a.initial b)
  have reg : invertible R Z (J.image (tipAt R τ f)) := by
    refine ⟨a.ports_with_units b sep,?_⟩
    obtain ⟨_,d⟩ := a.visible
    have g := (d.base_eq b (fun i j e => a.clean i j ((home_iff _ _ _).mp e))).1
    rwa [g,← a.reached b] at v
  rw [← q] at reg
  exact (with_units m (fun _ => List.mem_toFinset.symm)).mpr reg

end NR15.Root.Tags
