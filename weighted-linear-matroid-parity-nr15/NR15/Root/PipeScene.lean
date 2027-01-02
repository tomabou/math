import NR15.Root.PipeTrim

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
variable {v₀ v₁ : Col F}

structure Scene (R V : Finset ℕ) (A : Columns F) (a b : Col F)
    (U W : Finset ℕ) (B : Columns F) (c d : Col F) (L : Finset ℕ) (r : ℕ → ℕ) : Prop where
  logical : Triangle R V A
  external : Triangle U W B
  exposed : Exposed R V A L
  front : Front U W B (plus r L)
  cols : W ∩ plus r L = plus r (V ∩ L)
  left : Ends U (plus r L) c
  right : Ends U (plus r L) d
  trial : Tried L (V ∩ L) r A B a b c d

variable (w : Scene R V A a b U W B c d L r)
include w

theorem Scene.launch (s : Hall.Light U W B D)
    (q : ∀ j ∈ W ∩ D, ∀ i ∈ D, C j i = B j i)
    (q₀ : ∀ i ∈ D, v₀ i = c i) (q₁ : ∀ i ∈ D, v₁ i = d i) :
    let H := D ∩ plus r L ∩ L
    D ∩ plus r L = plus r H ∧ Slice R V A a b D (W ∩ D) C v₀ v₁ H r := by
  let H := D ∩ plus r L ∩ L
  have h : H ⊆ L := inter_subset_right
  have m := w.front.light s
  rw [w.cols] at m
  have e : D ∩ plus r L = plus r H := (w.trial.cover m).symm
  have n := w.front.keep s q
  rw [e] at n
  have y : W ∩ D ∩ plus r H = plus r (V ∩ H) := by
    rw [inter_assoc,inter_eq_right.mpr n.sub,← w.trial.cols h,← w.cols,inter_assoc,
      inter_eq_right.mpr (mono h)]
  have z (i) (t : i ∈ D) (u : i ∉ plus r H) : i ∉ plus r L :=
    fun g => u (e.subset (mem_inter.mpr ⟨t,g⟩))
  refine ⟨e,w.logical,?_,w.exposed.light w.logical (w.trial.light m),n,y,
    fun _ t a => (q₀ _ t).trans (w.left _ (s.sub t) (z _ t a)),
    fun _ t a => (q₁ _ t).trans (w.right _ (s.sub t) (z _ t a)),
    w.trial.trim h (fun _ t _ p => q _ (mem_inter.mp (y.symm.subset t)).1 _ (n.sub p))
      (fun _ t => q₀ _ (n.sub t)) (fun _ t => q₁ _ (n.sub t))⟩
  intro j t i p b
  rw [q _ t _ p]
  exact w.external _ (mem_inter.mp t).1 _ (s.sub p) b

theorem Scene.equivalent (s : Hall.Light U W B D) :
    (∃ P ⊆ U, Pair W B c d P) ↔ ∃ P ⊆ R, Pair V A a b P := by
  have k := w.launch s (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact (s.equivalent w.external).trans k.2.equivalent

end NR15.Root.Pipe
