import NR15.Root.PipeTurn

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
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}
variable (w : Slice R V A a b U W B c d H r)
    (p : Best R (Pair V A a b) P)
    (t : Tilt.Turn R V A C P E (fun _ => 0))
include w p t

theorem Slice.confirmed (v : Routed P V E r u₀ C) :
    Tried H (V ∩ H) r C (turn B C E) a b c d := by
  have h := w.light.active w.logical p.sub p.ok
  refine ⟨⟨w.trial.toPlaces,?_,?_⟩,w.trial.left,w.trial.right⟩
  · intro i z
    by_cases m : i ∈ E
    · obtain ⟨j,q,_,_,_,g⟩ := t.change _ m
      have e := (v _ m _ q g).1
      have d₀ := h (mem_inter.mp q).1
      rw [turn,ite_eq_left m,g]
      constructor
      · intro k u
        by_cases a₀ : r k = k
        · rw [a₀]
        have n := w.trial.free _ u a₀
        rw [Pi.single_eq_of_ne (show r k ≠ j from fun l => n (l.symm ▸ d₀)),
          Pi.single_eq_of_ne (show k ≠ j from fun l => a₀ (l.symm ▸ e))]
      intro k _ a₀
      exact Pi.single_eq_of_ne (fun l : k = j => a₀ (l.symm ▸ e)) _
    rw [turn,ite_eq_right m,t.same _ m]
    exact w.trial.flow _ z
  intro i z n
  have e : r i ∉ E := fun a₀ => w.trial.free _ (mem_inter.mp z).2 n (w.switched p t a₀)
  rw [turn,ite_eq_right e]
  exact w.trial.wire _ z n

theorem Slice.switched_top :
    Pair (V ∩ H) C a b P := by
  have m := w.light.active w.logical p.sub p.ok
  let z : Tilt.Turn H (V ∩ H) A C P E (fun _ => 0) := by
    refine ⟨t.sep,fun _ x => mem_inter.mpr ⟨t.transit x,w.switched p t x⟩,t.same,?_⟩
    intro i y
    obtain ⟨j,q,a₀,d₀,f,g⟩ := t.change _ y
    exact ⟨j,(select_inter m).symm.subset q,a₀,d₀,fun k n => f _ (w.light.sub n),g⟩
  exact (turn_top inter_subset_right z ((w.light.best w.logical).mp p)).ok

theorem Slice.expanded (v : Routed P V E r u₀ C) (h : i ∈ H)
    (x₀ : Project V C a b P i x) (z : Raised r P i x y) :
    Project W (turn B C E) c d (plus r P) (r i) y := by
  have f := w.light.active w.logical p.sub p.ok
  have a₀ := (w.confirmed p t v).project f (w.switched_top p t)
    h ((select_project f).mpr x₀) z
  apply (select_project (V:=W) (mono (r:=r) f)).mp
  rwa [w.cols]

theorem Slice.blank (v : Routed P V E r u₀ C) (h : i ∈ H)
    (e : r i ≠ i) (z : ∀ j ∈ P, r j ≠ r i)
    (x₀ : Vanish (plus r P) y) :
    Project W (turn B C E) c d (plus r P) i y := by
  have f := w.light.active w.logical p.sub p.ok
  have a₀ := (w.confirmed p t v).row_zero f (w.switched_top p t)
    h e z x₀
  apply (select_project (V:=W) (mono (r:=r) f)).mp
  rwa [w.cols]

end NR15.Root.Pipe
