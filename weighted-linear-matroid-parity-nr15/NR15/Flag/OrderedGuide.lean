import NR15.Flag.OrderedTF

/-! Interface between physical product tuples and the successful
two-test rays accepted at a local solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}

structure Guide (R : Menu I F) (h : I → I) (ρ : I → ℕ)
    (embed : (I → F) →ₗ[F] V) (encode : A → Finset I)
    (rel : A → A → Prop) (raw : A → V) : Prop where
  inj : Function.Injective encode
  order : ∀ a b, rel a b → Weak h ρ (encode a) (encode b)
  covers : ∀ x : Dual F V, ∀ S, Won R (test embed x) S → ∃ a, encode a = S
  hits : ∀ x : Dual F V, ∀ a, Won R (test embed x) (encode a) ↔ x (raw a) ≠ 0

namespace Guide
variable (b : Guide R h ρ embed encode rel raw)
  (q : NR15.Root.Flag.Ordered h ρ R w)
include b q

theorem source (i : Index embed w) :
    ∃ a, encode a = (w.get i.val).2 := by
  obtain ⟨x,v,z⟩ := outside (show read embed w i.val ∉ before F (read embed w) id i.val
    from i.prop)
  have d : Quiet (cols embed w) (rank embed w) i x :=
    fun j t => z _ (mem_before F _ ((reverse_lt (f:=(Subtype.val : Index embed w → Fin w.length))).mp t))
  have m : test embed x ⬝ᵥ (w.get i.val).1 ≠ 0 := by rw [pair]; exact v
  exact b.covers x _ (q.found _ _ _ (split i.val) _ (first d) m)

theorem lift {src : Index embed w → A}
    (e : ∀ i, encode (src i) = (w.get i.val).2) :
    Trace F rel raw src (cols embed w) (rank embed w) := by
  apply Queried.trace
  refine ⟨greedy_indep F (read embed w) Function.injective_id,
    reverse_inj Subtype.val_injective,?_,?_,?_⟩
  · intro x g a
    exact by_contradiction fun n => q.skip _ (lost g) _ ((b.hits _ _).mpr n)
  · intro i x d m
    apply (b.hits _ _).mp
    rw [e]
    exact q.found _ _ _ (split i.val) _ (first d) (by rw [pair]; exact m)
  intro i x d m a y t
  apply b.inj
  rw [e]
  have g := b.order _ _ y
  rw [e] at g
  exact q.forward _ _ _ (split i.val) _ (first d)
    (by rw [pair]; exact m) _ g ((b.hits _ _).mpr t)

theorem traced : ∃ src : Index embed w → A,
    (∀ i, encode (src i) = (w.get i.val).2) ∧
    Trace F rel raw src (cols embed w) (rank embed w) := by
  choose src e using b.source q
  exact ⟨src,e,b.lift q e⟩

end Guide
end NR15.Flag.Ordered.TF
