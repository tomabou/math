import NR53.LabelFee

/-! Slot membership for the two list extensions used by the scan. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

omit [Field F] [DecidableEq V] [DecidableEq F] [Fintype V] in
theorem extension (w : VL V) (p : List V) (real : V → Bool) (paths : V → List V) (z : V) :
    (∃ j, z ∈ (w.assign p real paths).bucket j) ↔ (∃ j, z ∈ w.bucket j) ∨ z ∈ p := by
  simp only [VL.assign,VL.push,List.mem_append,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨i,h|⟨h,_⟩⟩
    · exact .inl ⟨i,h⟩
    · exact .inr h
  · rintro (⟨i,h⟩ | h)
    · exact ⟨i,.inl h⟩
    · exact ⟨_,.inr ⟨h,rfl⟩⟩

omit [Field F] [Fintype V] [DecidableEq F] in
theorem batch_in (s : UMP.HI.State V F) (c : Config V) (f : UMP.HI.Fork V) (z : V) :
    z ∈ s.batch c f ↔ z ∈ entrances s f.arms := by
  simp only [UMP.HI.State.batch,List.mem_mergeSort,List.mem_dedup,entrances]

omit [Field F] [Fintype V] [DecidableEq F] in
theorem install_listed (p : List V) (paths : V → List V) (u : Option (V × V)) :
    (s.install c p paths u).Listed z ↔ s.Listed z ∨ (z ∈ p ∧ s.retired z = false) := by
  unfold UMP.HI.State.Listed
  change (∃ j, z ∈ (s.vl.assign (s.live p) c.real paths).bucket j) ↔ _
  rw [extension]
  simp [UMP.HI.State.live]

omit [Field F] [Fintype V] [DecidableEq F] in
theorem install_label (p : List V) (paths : V → List V) (u : Option (V × V)) :
    (s.install c p paths u).labeled z = true ↔ s.labeled z = true ∨ z ∈ p := by
  simp [UMP.HI.State.install]

omit [Field F] [Fintype V] [DecidableEq F] in
theorem add_listed (s : UMP.HI.State V F) (c : Config V) (p : List V) (y : V)
    (u : Option V) (z : V) : (c.lower s p y u).Listed z ↔ s.Listed z ∨ z = c.mate y := by
  simp only [UMP.HI.State.Listed,lower,extension,List.mem_singleton]

theorem new_label (ok : c.ChartSource s) (l : s.labeled x = false) : ¬s.Listed x :=
  fun m => Bool.noConfusion (l.symm.trans (listed_label ok m).1)

end NR53.Ordinary.HI
