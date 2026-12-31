import Rank2.Forest.FrameBatch

/-! Row indexing for one complement table after adding pivots and
growing the component. Distinct old pivots mean that new rows come
only from new pivots and newly absorbed columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix
open scoped Classical

structure Turn (I J T : Type) where
  e : I → J
  q : T → J
  old : J → Bool
  now : J → Bool
  keeps : ∀ j, old j = true → now j = true

namespace Turn

variable {I J T : Type} (a : Turn I J T)

def pivot := Sum.elim a.e a.q

abbrev Past := InsideRows a.old a.e
abbrev Next := InsideRows a.now a.pivot
abbrev Added := {j : J // a.old j = false ∧ a.now j = true}

def keep : a.Past ↪ a.Next where
  toFun i := ⟨Sum.inl i.val,a.keeps _ i.property⟩
  inj' _ _ h := Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))

abbrev Fresh := {n : a.Next // n ∉ Set.range a.keep}

def exchange : a.Past ⊕ a.Fresh ≃ a.Next :=
  (Equiv.sumCongr (Equiv.ofInjective a.keep a.keep.injective) (Equiv.refl a.Fresh)).trans
    (Equiv.sumCompl (fun n => n ∈ Set.range a.keep))

@[simp] theorem exchange_old (i : a.Past) : a.exchange (Sum.inl i) = a.keep i := rfl
@[simp] theorem exchange_new (d : a.Fresh) : a.exchange (Sum.inr d) = d.val := rfl

theorem fresh_left {i : I} {d : a.Fresh} (he : d.val.val = Sum.inl i) :
    a.old (a.e i) = false ∧ a.now (a.e i) = true := by
  have ht := d.val.property
  rw [he] at ht
  refine ⟨Bool.eq_false_iff.mpr fun h => d.property ⟨⟨i,h⟩,?_⟩,ht⟩
  exact Subtype.ext he.symm

def origin (d : a.Fresh) : a.Added ⊕ T :=
  match he : d.val.val with
  | Sum.inl i => Sum.inl ⟨a.e i,a.fresh_left he⟩
  | Sum.inr t => Sum.inr t

theorem injective (h : Function.Injective a.e) : Function.Injective a.origin := by
  intro d f he
  unfold origin at he
  apply Subtype.ext
  apply Subtype.ext
  split at he <;> split at he
  · next i hi j hj =>
    rw [hi,hj]
    exact congrArg Sum.inl (h (congrArg Subtype.val (Sum.inl.inj he)))
  · contradiction
  · contradiction
  · next i hi j hj => exact hi.trans ((congrArg Sum.inr (Sum.inr.inj he)).trans hj.symm)

abbrev Steps := a.Added ⊕ T ⊕ a.Fresh

variable [Fintype I] [Fintype J] [Fintype T]

theorem fresh_count (h : Function.Injective a.e) :
    Fintype.card a.Fresh ≤ Fintype.card a.Added + Fintype.card T := by
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective a.origin (a.injective h)

theorem step_count (h : Function.Injective a.e) :
    Fintype.card a.Steps ≤ 2*(Fintype.card T + Fintype.card a.Added) := by
  simp only [Steps,Fintype.card_sum]
  have := a.fresh_count h
  omega

end Turn
end Rank2.Forest.Space
