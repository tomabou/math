import NR15.Flag.OrderedBasis
import NR15.Root.Priority

/-! Vector-valued realization of a product of triangular candidates.
The scalar substitution lemmas at the root apply after composing with
any linear test vanishing on a specified prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
open NR15.Root.Slots
variable [Fintype J] [DecidableEq J] {Y : J → Type} {u : ∀ j, Y j → M}
  {r : ∀ j, Y j → ℕ} {a : ∀ j, Y j} {f : (J → M) → V}
  {t : J → M}

def Multi (F : Type) [Field F] [Module F M] [Module F V] (f : (J → M) → V) :=
  ∀ e : Dual F V, Separate F (e ∘ f)

theorem outside (z : x ∉ P) : ∃ e : Dual F V, e x ≠ 0 ∧ ∀ y ∈ P, e y = 0 := by
  obtain ⟨e,m,n⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
  refine ⟨e,m,fun y r => ?_⟩
  have d := Submodule.mem_map_of_mem (f:=e) r
  rwa [n,Submodule.mem_bot] at d

namespace Multi
variable (m : Multi F f)
include m

theorem expand (s : ∀ j, Set (Y j)) (seed : ∀ j, Y j)
    (b : Allowed (F:=F) u s t)
    (all : ∀ w, (∀ j, w j ∈ s j) → f (evaluate u w) ∈ P) : f t ∈ P := by
  by_contra h
  obtain ⟨e,n,z⟩ := outside h
  obtain ⟨w,a,q⟩ := lift (m e) seed b n
  exact q (z _ (all w a))

theorem strict (fit : Allowed (F:=F) u (NR15.Root.Slots.above r a) t)
    (better : ∃ i, t i ∈ span F (u i '' upper r a i))
    (earlier : ∀ b, Weak r a b → b ≠ a → f (evaluate u b) ∈ P) :
    f t ∈ P := by
  obtain ⟨i,z⟩ := better
  let s := fun j => if j = i then upper r a j else NR15.Root.Slots.above r a j
  apply m.expand s a
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [s,ite_eq_left rfl] using z
    simpa only [s,ite_eq_right e] using fit j
  intro b h
  refine earlier b ?_ ?_
  · intro j
    have k := h j
    dsimp only [s] at k
    split at k
    · exact Or.inr k
    exact k
  rintro rfl
  have k := h i
  simp [s,upper] at k

theorem leads (g : Triangular F u r a t)
    (earlier : ∀ b, Weak r a b → b ≠ a → f (evaluate u b) ∈ P)
    (new : f (evaluate u a) ∉ P) :
    Leads P (f t) (f (evaluate u a)) := by
  have q : f t ∈ P ⊔ span F {f (evaluate u a)} := by
    apply m.expand (NR15.Root.Slots.above r a) a g.fits
    intro b w
    by_cases e : b = a
    · rw [e]
      exact Submodule.mem_sup_right (subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left (earlier b w e)

  obtain ⟨y,v,w,p,h⟩ := Submodule.mem_sup.mp q
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp p
  refine ⟨d,?_,by rwa [← h,add_sub_cancel_right]⟩
  obtain ⟨e,z,k⟩ := outside new
  have top : Maximal (e ∘ f) u r a :=
    ⟨z,fun b w b' => Classical.byContradiction fun l => b' (k _ (earlier b w l))⟩
  intro c
  apply top.realize (m e) g
  rw [Function.comp_apply,← h,c,zero_smul,add_zero]
  exact k _ v

end Multi
end NR15.Flag.Ordered
