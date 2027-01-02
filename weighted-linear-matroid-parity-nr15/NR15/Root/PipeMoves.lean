import NR15.Root.PipeProjectNext
import NR15.Root.TiltPass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] [DecidableEq F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}
variable {A₁ B₁ : Columns F}
open Gate NR15.Root.Port
variable {g g₀ : Gate.Board} {D₀ D₁ : Factors F} {mask : Mem Bool}
    (w : Slice R V A a b (Gate.rows g) (Gate.cols g) (Gate.axis g D₀) c d H r)
    (p : Best R (Pair V A a b) P)
    (t : Tilt.Turn R V A C P E (fun _ => 0))
    (m₀ : Post H V r P C S T A₁ (Gate.axis g₀ D₁) X Y)
    (v₀ : Routed P V E r (Gate.family g) C)
    (g₁ : Change g g₀ D₁ E S T r)
include w p t m₀ v₀ g₁

theorem Slice.moves (o : Gate.Legal g D₀)
    (cast : ∀ L, Spark S T A₁ L → ∀ i ∈ L, Project V C a b P i (X i)) :
    Gate.Moves g D₀ g₀ D₁ c d (plus r P) E (turn (Gate.axis g D₀) C E) Y := by
  have z := w.moved p t v₀
  have k := z.pass o.dag
  refine ⟨?_,g₁.cut,g₁.output,g₁.input,g₁.copies,g₁.consistent,
    z.switch,k.1,k.2.1 _ _ (w.proof p),?_,?_,g₁.monochrome,g₁.same⟩
  · rw [g₁.rows]; exact w.after p m₀
  · intro i m
    obtain ⟨s,v⟩ := exists_settled g₀ D₁
    obtain ⟨h,y⟩ := light_of m₀.table g₁.rows g₁.cols v
    exact w.project_next p t m₀ v₀ h y.sub ((lamp v).mpr m) (cast _ y)
  intro j a i b e
  exact w.value p t m₀ v₀ (g₁.cols.subset a) (g₁.rows.subset b) e

end NR15.Root.Pipe
