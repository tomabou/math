import NR15.Flag.OrderedTrace

/-! Pull a local trace back to actual leaf labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
variable [DecidableEq D]
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {blank : I} {B : Finset D}
open NR15.Root.Slots
variable [Fintype J] [DecidableEq J] {Y : J → Type} {u : ∀ j, Y j → M}
  {r : ∀ j, Y j → ℕ} {a : ∀ j, Y j} {f : (J → M) → V}
  {old : J → Finset D → M → Prop}
  {piece : J → Finset D → Finset D} {unite : (∀ j,Y j) → Finset D}
  {group : ∀ j,Y j → Finset D} {prio : (∀ j,Y j) → K}


variable {src : I → ∀ j,Y j}

theorem Merge.traced (m : Merge old group piece real unite f)
    (sep : Multi F f)
    (seed : ∀ j,Y j)
    (child : ∀ j, Catalog F (old j) (u j) (group j) (r j))
    (a : Trace F (Weak r) (form u f) src v rank) :
    Catalog F real v (unite ∘ src) rank := by
  refine ⟨fun i => m.emit (src i),?_,?_,?_⟩
  · intro i x e
    obtain ⟨t,h,rfl⟩ := m.back _ _ e
    refine (sep.leads (u:=u) (a:=src i) (r:=r) ?_ (a.upper i) (a.fresh i)).trans
      (a.leading i)
    intro j
    specialize h j
    rw [Function.comp_apply,m.split] at h
    exact (child j).leading _ _ h
  · intro i B x e g
    obtain ⟨l,j,d⟩ := m.more _ _ _ e g
    obtain ⟨t,h,rfl⟩ := m.back _ _ e
    exact sep.strict (u:=u) (a:=src i) (r:=r)
      (fun j => (child j).fit (h j) (l j))
      ⟨j,(child j).strict _ _ _ (h j) d⟩ (a.upper i)
  intro B x e
  obtain ⟨t,h,rfl⟩ := m.back _ _ e
  refine sep.expand (u:=u) (fun _ => Set.univ) seed ?_ ?_
  · intro j
    rw [Set.image_univ]
    exact (child j).full _ _ (h j)
  exact fun b _ => a.full b

end NR15.Flag.Ordered
