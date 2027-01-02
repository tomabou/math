import NR15.Root.PipeFront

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

structure Slice (R V : Finset ℕ) (A : Columns F) (a b : Col F)
    (U W : Finset ℕ) (B : Columns F) (c d : Col F) (H : Finset ℕ) (r : ℕ → ℕ) : Prop where
  logical : Triangle R V A
  external : Triangle U W B
  light : Hall.Light R V A H
  front : Front U W B (plus r H)
  cols : W ∩ plus r H = plus r (V ∩ H)
  left : Ends U (plus r H) c
  right : Ends U (plus r H) d
  trial : Tried H (V ∩ H) r A B a b c d

variable (w : Slice R V A a b U W B c d H r)
include w

theorem Slice.equivalent :
    (∃ P ⊆ U, Pair W B c d P) ↔ ∃ P ⊆ R, Pair V A a b P := by
  rw [w.front.pair w.external w.left w.right,w.cols,w.light.equivalent w.logical]
  constructor
  · rintro ⟨P,u,p⟩
    exact ⟨_,inter_subset_right,w.trial.down u p⟩
  rintro ⟨P,u,p⟩
  exact ⟨_,mono u,w.trial.up u p⟩

theorem Slice.best (s : Best U (Pair W B c d) Q) :
    let P := Q ∩ H
    Q = plus r P ∧ Best R (Pair V A a b) P ∧ P ⊆ H := by
  rw [w.front.best w.external w.left w.right,w.cols] at s
  exact ⟨(w.trial.matching s.sub s.ok).symm,(w.light.best w.logical).mpr
    (w.trial.best s),inter_subset_right⟩

theorem Slice.proof (p : Best R (Pair V A a b) P) :
    Best U (Pair W B c d) (plus r P) := by
  rw [w.front.best w.external w.left w.right,w.cols]
  exact w.trial.raised ((w.light.best w.logical).mp p)

end NR15.Root.Pipe
