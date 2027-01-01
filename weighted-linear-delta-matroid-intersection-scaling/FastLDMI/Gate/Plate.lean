import FastLDMI.Global.Concrete.Search

/-! # The domain of a physical root-search procedure

The assertion is over the actual mate, view and arguments produced by
the search. It asks for a finite derivation of the call, without any
reference to its default value. No test of this assertion is executed.
-/
open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate
open Global Global.Finder Scaling
noncomputable section

def restrict {A B : Type} (P : A → Prop) (p : Scaling.Task A B) : Scaling.Task A B :=
  fun x y t => p x y t ∧ P x

theorem restrict_det {A B : Type} {P : A → Prop} {p : Scaling.Task A B}
    (h : p.Deterministic) : (restrict P p).Deterministic :=
  fun a b => h a.1 b.1

theorem restrict_under {A B : Type} {P : A → Prop} {p : Scaling.Task A B}
    {x : A} {y : B} {n : ℕ} (h : p.Under x y n) (r : P x) :
    (restrict P p).Under x y n := by
  obtain ⟨t,w,b⟩ := h
  exact ⟨t,⟨w,r⟩,b⟩

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def ready (d : Platter.Concrete.Settings (Axes T I) K)
    (tt : Axis T) (ii : Axis I) (h : Compressed.Catalog) (n : ℕ)
    (x : Platter.In T I K) : Prop :=
  let live := x.2.2.2.1
  let g := x.2.2.2.2.1
  let mate := (Pulse.tab d.axis Platter.opposite).val
  let v := (Platter.Concrete.form d mate x.1 x.2.1 x.2.2.1 g).val
  ∃ y k, Platter.routine tt ii d.axis h n v.2.1 v.1
    (v.2.1,v.2.2.1,v.2.2.2,live,g) y k

end
end FastLDMI.Gate
