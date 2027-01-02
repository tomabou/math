import NR53.DrainSource
import NR53.DieTable

/-! The current non-gate classes are exactly the paired physical axes. The proof uses the current stack history even after opening and merging old classes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}

local notation "rc" => (Sum.inl : Fin p → Name p S)

theorem on_leg (i : Fin n) : i ∈ Set.range (layout τ).leg ↔ ∃ j, τ.name i = rc j := by
  constructor
  · rintro ⟨⟨j,b⟩,rfl⟩
    exact ⟨j,by simp [layout,Reprice.Task.name]⟩
  · rintro ⟨j,h⟩
    rcases τ.pairs i h with t|t
    · exact ⟨(j,false),t.symm⟩
    · exact ⟨(j,true),t.symm⟩

theorem from_leg (i : Fin n) (V : Selection p) :
    i ∈ (layout τ).order V ↔ ∃ j ∈ V, τ.name i = rc j := by
  rw [Layout.real]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,rfl⟩
    simp [layout,Reprice.Task.name]
  · intro h
    rcases τ.pairs i h with t|t
    · exact ⟨false,t⟩
    · exact ⟨true,t⟩

namespace Source
variable (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
include z₀ c

theorem real_part (i : Fin n) :
    i ∈ Set.range (layout τ).leg ↔ R.ofAxis i ∈ others R f := by
  rw [on_leg]
  refine ⟨?_,z₀.real_leaf c _⟩
  rintro ⟨j,d⟩ h
  obtain ⟨v,hv,t⟩ := protected_of_home c.aux.single i h
  obtain ⟨k,rfl⟩ := c.pins.all v hv
  have a := z₀.filed.named c k
  rcases t with rfl|rfl
  · rw [a.2,τ.right] at d
    contradiction
  · rw [a.1,τ.left] at d
    contradiction

theorem flat_other (i : Fin n) (m₀ : i ∉ Set.range (layout τ).leg) :
    (z.2 i.val).2.1 = 0 := by
  apply (z₀.filed.trace.depth i).head.mp
  apply c.flat i
  apply protected_of_home c.aux.single
  exact not_not.mp (mt (z₀.real_part c i).mpr m₀)

end Source

end NR53.Branched
