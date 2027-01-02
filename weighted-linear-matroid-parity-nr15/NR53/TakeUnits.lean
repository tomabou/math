import NR53.RootMinor
import NR53.PresetTest

/-! The prescribed axes are exactly the physical positions of the
old singletons lost in the exchange. They never include a dummy. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}
open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}
variable {m : Fin n → Fin n} {i : Fin n}

section

def taken (R : Hubs D H) (T : Selection r) :=
  (univ.filter (fun i : ↥S => i.val ∉ T)).image (fun i => R.tip (.inr i))

theorem taken_iff : i ∈ taken R T ↔ ∃ j : ↥S, j.val ∉ T ∧ R.tip (.inr j) = i := by
  simp [taken]

namespace Physical
variable (a : Physical A e R place g)
include a

theorem port_inj (Q : Finset (Name p S)) : Function.Injective (R.port Q) := by
  rw [show R.port Q = place ∘ label Q from funext (a.lab Q)]
  exact a.inj.comp (label_inj Q)

theorem name_off (j : Name p S) :
    R.tag j ∈ others R g ↔ ∀ i, j ≠ .inr i := by
  change ¬g (R.hub (R.tag j)) ↔ _
  rw [a.hub_slot,a.mask]
  simp [dummy]

theorem not_temp (q : confined R (others R g) Q) (u : Describes J K S T Q) :
    Describes J K S S Q := by
  refine ⟨Subset.refl _,u.real,fun i => ?_⟩
  simp
  exact fun d => (a.name_off _).mp (q _ d) i rfl

theorem only_real (u : Describes J K S S Q) : confined R (others R g) Q := by
  intro j h
  rw [a.name_off]
  rintro i rfl
  simpa using (u.unit i).mp h

theorem union_inj (c : confined R (others R g) Q) (T : Selection r) :
    Function.Injective (injectPorts R (taken R T) Q) := by
  have n (i : ↥(taken R T)) (j : Ports Q) : i.val ≠ R.port Q j := by
    obtain ⟨k,_,v⟩ := taken_iff.mp i.property
    rw [← v,a.tip_slot,a.lab]
    intro e
    have s : Sum.inr k = j.1.val := congrArg Prod.fst (a.inj e)
    exact (a.name_off _).mp (c _ j.1.property) k s.symm
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (n i j e).elim
  · exact (n j i e.symm).elim
  · exact congrArg Sum.inr (a.port_inj _ e)

end Physical

end

/-! Identify precisely the rows removed and columns inserted,
without requiring the number of consumed units to be two. -/
namespace Physical
variable (a : Physical A e R place g)

include a

theorem combined (u : Describes J K S S Q) (T : Selection r) :
    Set.range (injectPorts R (taken R T) Q) = Set.range (place ∘ names J K S T) := by
  ext z
  constructor
  · rintro ⟨i|⟨⟨j|j,h⟩,b⟩,rfl⟩
    · obtain ⟨l,v,d⟩ := taken_iff.mp i.property
      refine ⟨.inl (.inr ⟨l.val,mem_sdiff.mpr ⟨l.property,v⟩⟩),?_⟩
      rw [a.tip_slot] at d
      exact d
    · change R.port Q (⟨.inl j,h⟩,b) ∈ _
      rw [a.lab]
      rcases (u.real j).mp h with t|t
      · exact ⟨.inl (.inl (⟨j,t⟩,b)),rfl⟩
      · exact ⟨.inr (⟨j,t⟩,b),rfl⟩
    · have y := (u.unit j).mp h
      simp at y
  · rintro ⟨((⟨i,b⟩|i)|⟨i,b⟩),rfl⟩
    · exact ⟨.inr (⟨.inl i.val,(u.real i).mpr (.inl i.property)⟩,b),a.lab _ _⟩
    · obtain ⟨l,t⟩ := mem_sdiff.mp i.property
      let j : ↥S := ⟨i.val,l⟩
      exact ⟨.inl ⟨_,taken_iff.mpr ⟨j,t,rfl⟩⟩,a.tip_slot (.inr j)⟩
    · exact ⟨.inr (⟨.inl i.val,(u.real i).mpr (.inr i.property)⟩,b),a.lab _ _⟩

theorem combined_test (v : Completed A J S) (u : Describes J K S S Q) (t : T ⊆ S) :
    invertible R (taken R T) Q ↔ Completed A K T := by
  rw [invertible,and_iff_right (a.union_inj (a.only_real u) T),a.combined u T,
    ← regular_iff_completed v e K t,← a.sub,range_regular,
    and_iff_right (a.inj.comp (names_inj J K S T))]

end Physical

end NR53.Ordinary
