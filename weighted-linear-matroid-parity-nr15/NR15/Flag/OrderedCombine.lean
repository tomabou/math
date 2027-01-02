import NR15.Flag.OrderedCatalog

/-! Propagation of strict support enlargement across a local product,
followed by a triangular change in the displayed representative. -/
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

structure Merge (old : J → Finset D → M → Prop)
    (group : ∀ j,Y j → Finset D) (piece : J → Finset D → Finset D)
    (real : Finset D → V → Prop) (unite : (∀ j,Y j) → Finset D)
    (f : (J → M) → V) : Prop where
  emit : ∀ a, ∃ x, real (unite a) x
  back : ∀ B x, real B x → ∃ t, (∀ j, old j (piece j B) (t j)) ∧ f t = x
  split : ∀ a j, piece j (unite a) = group j (a j)
  more : ∀ a B x, real B x → unite a ⊂ B →
    (∀ j, group j (a j) ⊆ piece j B) ∧ ∃ j, group j (a j) ⊂ piece j B

def form (u : ∀ j, Y j → M) (f : (J → M) → V) (a : ∀ j,Y j) := f (evaluate u a)

namespace Merge
variable [Finite (∀ j,Y j)] {out : ↥(greedy F (form u f) prio) → V}
  {order : ↥(greedy F (form u f) prio) → ℕ}

theorem combine (m : Merge old group piece real unite f)
    (sep : Multi F f)
    (seed : ∀ j,Y j)
    (child : ∀ j, Catalog F (old j) (u j) (group j) (r j))
    (earlier : ∀ a b, Weak r a b → b ≠ a → prio b < prio a)
    (displays : Copy F (form u f) prio out)
    (sort : ∀ i j, order i < order j ↔ prio j.val < prio i.val) :
    Catalog F real out (unite ∘ Subtype.val) order := by
  have same (i : ↥(greedy F (form u f) prio)) :
      high F out order i = before F (form u f) prio i.val := by
    rw [displays.same,high]
    simp only [sort]
  refine ⟨fun i => m.emit i.val,?_,?_,?_⟩
  · intro i x e
    obtain ⟨t,h,rfl⟩ := m.back _ _ e
    rw [same]
    refine (sep.leads (u:=u) (a:=i.val) (r:=r) ?_ ?_ i.prop).trans (displays i)
    · intro j
      specialize h j
      rw [Function.comp_apply,m.split] at h
      exact (child j).leading _ _ h
    exact fun b p q => mem_before F (form u f) (earlier _ _ p q)
  · intro i B x e g
    obtain ⟨l,j,d⟩ := m.more _ _ _ e g
    obtain ⟨t,h,rfl⟩ := m.back _ _ e
    rw [same]
    exact sep.strict (u:=u) (a:=i.val) (r:=r)
      (fun j => (child j).fit (h j) (l j))
      ⟨j,(child j).strict _ _ _ (h j) d⟩
      (fun b p q => mem_before F (form u f) (earlier _ _ p q))
  intro B x e
  obtain ⟨t,h,rfl⟩ := m.back _ _ e
  refine sep.expand (u:=u) (fun _ => Set.univ) seed ?_ ?_
  · intro j
    rw [Set.image_univ]
    exact (child j).full _ _ (h j)
  exact fun b _ => displays.complete _ (fits:=fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ => subset_span (Set.mem_range_self _)) b trivial

end Merge
end NR15.Flag.Ordered
