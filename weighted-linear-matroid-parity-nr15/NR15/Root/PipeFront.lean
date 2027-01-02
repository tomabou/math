import NR15.Root.PipeLamp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall Gate NR15.Root.Port
variable {g g₀ : Gate.Board} {D₀ D₁ : Factors F} {mask : Mem Bool} {t : Gate.Tape}

/-- At one trial all paths to the terminals lie inside S. Retired and
not-yet-born positions still occur in the static DAG, outside S. -/
structure Front (R V : Finset ℕ) (A : Columns F) (S : Finset ℕ) : Prop where
  sub : S ⊆ R
  base : R \ V ⊆ S
  cross : ∀ j ∈ V ∩ S, ∀ i ∈ R, i ∉ S → A j i = 0

def Ends (R S : Finset ℕ) (a : Col F) := ∀ i ∈ R, i ∉ S → a i = 0

variable (w : Front R V A S)
include w

theorem Front.light (h : Hall.Light R V A H) : Hall.Light S (V ∩ S) A (H ∩ S) := by
  refine ⟨inter_subset_right,?_,?_,?_⟩
  · intro i m
    obtain ⟨u,z⟩ := mem_sdiff.mp m
    exact mem_inter.mpr ⟨h.base (mem_sdiff.mpr ⟨w.sub u,fun v => z (mem_inter.mpr ⟨v,u⟩)⟩),u⟩
  · intro j m n i p
    obtain ⟨u,z⟩ := mem_inter.mp m
    exact h.quiet _ u (fun a => n (mem_inter.mpr ⟨a,z⟩)) _ (mem_inter.mp p).1
  intro j m
  obtain ⟨u,z⟩ := mem_inter.mp m
  obtain ⟨i,p,d⟩ := h.lit _ (mem_inter.mpr ⟨(mem_inter.mp u).1,(mem_inter.mp z).1⟩)
  exact ⟨i,mem_inter.mpr ⟨p,by_contra fun n => d (w.cross _ u _ (h.sub p) n)⟩,d⟩

variable (t₀ : Triangle R V A) (x₀ : Ends R S a) (y₀ : Ends R S b)
include t₀ x₀ y₀

theorem Front.inside (p : P ⊆ R) (q : Pair V A a b P) : P ⊆ S := by
  by_contra n
  obtain ⟨i,m,y⟩ := exists_max_image (P \ S) id (sdiff_nonempty.mpr n)
  obtain ⟨h,z⟩ := mem_sdiff.mp m
  have e (j) (v : j ∈ P ∩ V) : A j i = 0 := by
    obtain ⟨l,u⟩ := mem_inter.mp v
    by_cases r : j ∈ S
    · exact w.cross _ (mem_inter.mpr ⟨u,r⟩) _ (p h) z
    exact t₀ _ u _ (p h) (y j (mem_sdiff.mpr ⟨l,r⟩))
  have u := q.inject (Pi.single i 1) (fun j t => (read_single h _).trans (e _ t))
    ((read_single h _).trans (x₀ _ (p h) z))
    ((read_single h _).trans (y₀ _ (p h) z)) _ h
  exact one_ne_zero (by simpa using u : (1:F) = 0)

theorem Front.pair :
    (∃ P ⊆ R, Pair V A a b P) ↔ ∃ P ⊆ S, Pair (V ∩ S) A a b P := by
  constructor
  · rintro ⟨P,s,p⟩
    have z := w.inside t₀ x₀ y₀ s p
    exact ⟨P,z,(select_pair z).mpr p⟩
  rintro ⟨P,s,p⟩
  exact ⟨P,s.trans w.sub,(select_pair s).mp p⟩

theorem Front.best :
    Best R (Pair V A a b) P ↔ Best S (Pair (V ∩ S) A a b) P := by
  constructor
  · intro h
    have z := w.inside t₀ x₀ y₀ h.sub h.ok
    exact ⟨z,(select_pair z).mpr h.ok,fun _ s b => h.top _ (s.trans w.sub) ((select_pair s).mp b)⟩
  intro h
  exact ⟨h.sub.trans w.sub,(select_pair h.sub).mp h.ok,fun _ s b =>
    h.top _ (w.inside t₀ x₀ y₀ s b) ((select_pair (w.inside t₀ x₀ y₀ s b)).mpr b)⟩

end NR15.Root.Pipe
