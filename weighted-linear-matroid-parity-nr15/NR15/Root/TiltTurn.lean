import NR15.Root.TiltHigh

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


/-- Redirect any number of higher copies straight to their own row. -/
structure Turn (R V : Finset ℕ) (A B : Columns F)
    (P E : Finset ℕ) (m : ℕ → ℕ) : Prop where
  sep : Disjoint P E
  transit : E ⊆ V
  same : ∀ i ∉ E, B i = A i
  change : ∀ i ∈ E, ∃ j ∈ P ∩ V, j < i ∧ m j = m i ∧
    (∀ k ∈ R, A j k = A i k) ∧ B i = Pi.single j (-1)

theorem Turn.switch (t : Turn R V A B P E m) : Switch R V A B m P E := by
  refine ⟨t.sep,fun _ _ h _ _ => congrFun (t.same _ h) _,fun i _ n => ?_⟩
  obtain ⟨j,p,l,e,g,y⟩ := t.change i n
  exact ⟨j,p,l,e,g,fun _ _ z => by rw [y,Pi.single_eq_of_ne z]⟩

theorem Turn.split (t : Turn R V A B P (insert i E) m) (n : i ∉ E) (u : V ⊆ R) :
    ∃ C j, Turn R V A C P E m ∧ Lead R V {i} j C ∧ j ∈ P ∧ B = raise {i} j C := by
  obtain ⟨j,p,l,e,g,y⟩ := t.change i (mem_insert_self ..)
  obtain ⟨w,v⟩ := mem_inter.mp p
  let C := Function.update B i (A i)
  have a : j ∉ insert i E := disjoint_left.mp t.sep w
  have b : i ∈ V := t.transit (mem_insert_self ..)
  have z : C j = A j := (Function.update_of_ne l.ne _ _).trans (t.same j a)
  have d : C i = A i := Function.update_self ..
  refine ⟨C,j,⟨t.sep.mono_right (subset_insert _ _),(subset_insert _ _).trans t.transit,?_,?_⟩,
    ⟨singleton_subset_iff.mpr (u b),singleton_subset_iff.mpr b,u v,v,?_,?_⟩,w,?_⟩
  · intro k h
    by_cases q : k = i
    · rwa [q]
    exact (Function.update_of_ne q _ _).trans (t.same _ (fun r => h ((mem_insert.mp r).resolve_left q)))
  · intro k h
    obtain ⟨r,s,g,k₀,x,o⟩ := t.change k (mem_insert_of_mem h)
    exact ⟨r,s,g,k₀,x,(Function.update_of_ne (show k ≠ i from fun a => n (a ▸ h)) _ _).trans o⟩
  · intro k h
    rwa [mem_singleton.mp h]
  · intro k h r m
    rw [mem_singleton.mp h,z,d,g r m]
  ext k r
  by_cases q : k = i
  · simp [raise,q,y]
  simp [C,raise,q]

end NR15.Root.Tilt
