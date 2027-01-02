import NR15.Tier.WithMap
import NR15.Tier.Cleared
import NR15.Root.Determined

/-! Recover the original monomial, including its ordered list of distinct
axes. This relation retains the full physical response before removing
higher charges. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Origin
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {J : Finset L} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L} {u : Fin n → Fin n → F}

def SourceWord (τ : Reprice.Task K n) (f : L → K) (J : Finset L) (l : List (Fin n)) :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ ∃ j ∈ J, τ.name i = f j

def Physical (a : Alt A) (τ : Reprice.Task K n) (f : L → K)
    (_R : Hubs D H) (T : Set H) (u : Fin n → Fin n → F)
    (Q : H → Tagged F (Fin n) L) : Prop :=
  ∀ {J w b x y}, Use Q T J w b x y →
    ∃ l, SourceWord τ f J l ∧
      (matrixForm D.form).C x = Wedge.push (extend u) ((matrixForm a).C (term F l))

variable (g : Drain.Data A τ f pay R p s h P T)
  (flat : ∀ i, (h i).2.1 = 0)

include g flat in
theorem in_ports (J : Finset L) :
    Function.Injective (R.port (J.image (tipAt R τ f))) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ e
  have tag : R.tag i = R.tag j := by
    rw [← R.port_tag _ (i,c),← R.port_tag _ (j,d),e]
  have v : i = j := by
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨j,_,rfl⟩ := mem_image.mp v
    change R.tag (tipAt R τ f i) = R.tag (tipAt R τ f j) at tag
    rw [tip_tag,tip_tag,pos,g.owner flat,τ.left,g.unique.eq_iff] at tag
    subst j; rfl
  subst j
  cases c <;> cases d
  · rfl
  · exact False.elim (R.diff i.val e)
  · exact False.elim (R.diff i.val e.symm)
  · rfl

include g flat in
theorem base (a : Alt A) (v : View A (Recording.label τ) h (Wedge.home R) D.B u) :
    Physical a τ f R T u (leafTags R τ f p s) := by
  have mat := (v.base_eq flat (fun i j e => g.clean i j ((home_iff _ _ _).mp e))).1
  have axis_eq (i) : u i = axis F i := by
    cases v.here i with
    | leaf _ _ _ _ e => exact e i rfl
    | node _ _ _ t =>
      have := t.exists_at i rfl
      rw [flat] at this
      omega
  have eq : extend u = LinearMap.id := by
    apply (Pi.basisFun F _).ext
    intro i
    rw [Pi.basisFun_apply]
    change extend u (axis F i) = _
    rw [extend_axis,axis_eq]
    rfl
  intro J w b x y q
  obtain ⟨l,n,_,rfl,r⟩ := q.word (g.initial flat)
  let E := J.image (tipAt R τ f)
  obtain ⟨m,rfl⟩ := list_lift (T := E) l (fun i h => by
    rw [← List.mem_toFinset,r] at h;exact h)
  have all (i : ↥E) : i ∈ m := by
    obtain ⟨j,z,u⟩ := List.mem_map.mp (show i.val ∈ m.map Subtype.val from
      List.mem_toFinset.mp (r.symm ▸ i.property))
    exact Subtype.ext u ▸ z
  refine ⟨(doubleList m).map (R.port E),⟨(nodup_double n.of_map).map (in_ports g flat _),?_⟩,?_⟩
  · intro i
    have x := Set.ext_iff.mp (g.reached flat J ∅) i
    rw [List.mem_map]
    change (∃ j : Ports E, j ∈ doubleList m ∧ R.port E j = i) ↔ _
    rw [show (∃ j : Ports E, j ∈ doubleList m ∧ R.port E j = i) ↔
        i ∈ Set.range (injectPorts R ∅ E) from ?_,x]
    · simp [scope]
    constructor
    · rintro ⟨j,_,e⟩;exact ⟨.inr j,e⟩
    rintro (⟨j|⟨j,c⟩,e⟩)
    · exact (notMem_empty _ j.property).elim
    exact ⟨_,(mem_double m j c).mpr (all _),e⟩
  · rw [bundle_word,term,Tree.word_map,eq]
    subst A
    simp [Wedge.push]

end NR15.Tier.Origin
