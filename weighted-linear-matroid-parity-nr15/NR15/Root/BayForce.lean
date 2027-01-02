import NR15.Root.BayDisplay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


theorem At.supported (r : At K P V Y f v) (t : Bool → I) (j : Transit.Probes P V) :
    On (inputs P V Y t j) (shaft P V v t j) := by
  cases j with
  | inl j => exact (r.radical _ j.property).1
  | inr α => exact on_axis (mem_singleton_self _)

theorem At.nz (r : At K P V Y f v) (t : Bool → I) (j : Transit.Probes P V) :
    shaft P V v t j ≠ 0 := by
  cases j with
  | inl j => exact r.nonzero _ j.property
  | inr α =>
    intro e
    change axis F (t α) = 0 at e
    have h := congrFun e (t α)
    simp [axis] at h

include w q

theorem Plan.force (r : At K P V Y f v) (z : Display K P V p v t A a b)
    (h : Nonsingular K (whole P Y t)) : Pair V A a b P ∧ Rays K P V Y f v := by
  have g := w.pile q r z
  have e := g.inject (Hollow.independent (r.supported t) (r.nz t) (w.apart q)) h
  refine ⟨table_pair w.two e,fun j m => ⟨r.radical _ m,r.quiet _ m,r.nonzero _ m,?_⟩⟩
  intro x a l
  let c := fun i => if i = j then 0 else (K *ᵥ x) (p i)
  have y := w.transit q (c:=c) m a l (ite_eq_left rfl)
    (fun _ _ n => (ite_eq_right n).symm)
  obtain ⟨d,f⟩ := g.resolve e h (a.1.mono (sub_whole (mem_inter.mp m).1))
    ⟨_,fun _ b => y.linked b⟩
  exact ⟨d (.inl ⟨j,m⟩),localize (r.supported t) (w.apart q) (.inl ⟨j,m⟩) a.1 f⟩

end NR15.Root.Bay
