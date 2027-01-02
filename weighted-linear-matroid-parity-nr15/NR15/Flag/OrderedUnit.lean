import NR15.Flag.OrderedTrace

/-! Adding the missing unit at last priority. -/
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
variable {A : Type} {ord : A → A → Prop} {raw : A → V}
   {src : I → A} {w : I → V}

def extra {A : Type} (base : A) (u : I → A) : Option I → A
  | none => base
  | some i => u i

def aboveRank (rank : I → ℕ) : Option I → ℕ
  | none => 0
  | some i => rank i+1

theorem extra_high {z : V} (i : I) :
    high F (extra z w) (aboveRank rank) (some i) = high F w rank i := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_|j,t,rfl⟩
    · exact False.elim ((Nat.not_lt_zero _) t)
    exact subset_span ⟨_,Nat.lt_of_succ_lt_succ t,rfl⟩
  apply span_le.mpr
  rintro _ ⟨j,t,rfl⟩
  exact subset_span ⟨some j,Nat.succ_lt_succ t,rfl⟩

theorem none_high (z : V) (rank : I → ℕ) :
    high F (extra z w) (aboveRank rank) none = span F (Set.range w) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_|j,t,rfl⟩
    · exact False.elim ((Nat.not_lt_zero _) t)
    exact subset_span (Set.mem_range_self _)
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact subset_span ⟨some j,Nat.zero_lt_succ _,rfl⟩

namespace Trace
variable {base : A} {c : A → V}
    (a : Trace F ord raw src w rank)
include a

theorem active (z : raw base = 0) (i : I) : src i ≠ base := by
  intro e
  apply a.fresh i
  rw [e,z]
  exact zero_mem _

theorem add (z : raw base = 0)
    (u : c base ∉ span F (Set.range w))
    (p : ∀ t, t ≠ base → c t = raw t)
    (l : ∀ t, t ≠ base → ¬ord t base) :
    Trace F ord c (extra base src) (extra (c base) w) (aboveRank rank) := by
  refine ⟨linearIndependent_option.mpr ⟨a.indep,u⟩,?_,?_,?_,?_⟩
  · rintro (_|i) (_|j) h <;> simp [aboveRank] at h ⊢
    exact a.sorted h
  · rintro (_|i)
    · exact ⟨1,one_ne_zero,by simp [extra]⟩
    rw [extra_high,extra,extra,p _ (a.active z _)]
    exact a.leading _
  · rintro (_|i) t e n
    · rw [none_high,p _ n]
      exact a.full t
    have g : t ≠ base := by
      rintro rfl
      exact l _ (a.active z i) e
    rw [extra_high,p _ g]
    exact a.upper i t e n
  intro t
  by_cases e : t = base
  · rw [e]
    exact subset_span ⟨none,rfl⟩
  rw [p _ e]
  exact span_mono (fun _ h => by
    obtain ⟨i,rfl⟩ := h
    exact ⟨some i,rfl⟩) (a.full t)

end Trace
end NR15.Flag.Ordered
