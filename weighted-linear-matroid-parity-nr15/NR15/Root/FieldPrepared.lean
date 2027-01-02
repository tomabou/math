import NR15.Root.FieldMono
import NR15.Root.TFService

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

variable {D E : Finset T} {b : Section T F} {c : Section I F}
    {L : List (Section T F)} {n : ℕ}
variable {χ : I → Bool} {d u : Bool}
open Hubs
open Flag.M1
variable {e : I → ℕ} {v : Seed F} {l₀ : Stack} {D₀ : Mem F} {A : Inventory F} {q : Mem ℕ}
    {p : I → ℤ} {k₀ : ℕ}

structure Prepared (K : Matrix I I F) (h : I → I) (T : Finset I)
    (e : I → ℕ) (χ : I → Bool) (v : Seed F) : Prop extends Yard K h T where
  grade : Graded K χ Bool.not
  stored : Stored (within T (mask K h)) (owner all idem) (here T e) (here T χ) v

theorem no_price : Graded K (fun _ => (0 : ℤ)) Neg.neg := by
  intro i j _
  simp

def blockWork (χ : I → Bool) (T : Finset I) :=
  Partition.wage T.card ((dark χ T).card+1)

variable (w : Prepared K h T e χ v)
include w

theorem Prepared.work :
    ∃ A L, (Partition.solve F).Runs v A (blockWork χ T) ∧
      OrderedParts K h (T.card/2) T L ∅ ∧ Print e L A ∧
      Toned χ (fun _ => 0) L := by
  obtain ⟨A,L,c,g⟩ := Partition.produced w.stored w.stars
    ((grade_mask w.grade).sub _) no_price
  rw [R,Partition.dark_cast,Fintype.card_coe] at c
  have d := w.parts g.order
  rw [Fintype.card_coe,cast_full,show castOut (∅ : Finset ↥T) = ∅ from image_empty _] at d
  exact ⟨_,_,c,d,g.coded.lift,g.tint.lift⟩

theorem Prepared.one (m : MonoRow χ d f) (p : ∀ i ∈ T, D₀ (e i) = f i) :
    let y := M1.process (v,D₀)
    (Partition.job M1.pay_process).Runs (v,D₀) y (2*(T.card+1)*((dark χ T).card+1)) ∧
      ∃ L U, Reached K h T f T L U ∧ Stack.Lists y.2 (U.image e) := by
  have b : Graded (within T (mask K h)) (here T χ) Bool.not := (grade_mask w.grade).sub _
  have q : ∃ r, MonoRow (here T χ) r (cut T f) := ⟨d,fun i => m _⟩
  have z : ∀ i : T, D₀ (here T e i) = cut T f i := fun i => p _ i.property
  have c := M1.process_cost w.stored w.stars b q z
  obtain ⟨L,U,a,_,u,_⟩ := M1.selected w.stored w.stars b q z no_price ⟨0,fun _ _ => rfl⟩
  rw [N,R,Partition.dark_cast,Fintype.card_coe] at c
  have t := w.reaches a
  rw [cast_full] at t
  exact ⟨⟨_,c,le_rfl,by positivity⟩,_,_,t,by rw [← image_cast]; exact u⟩

end NR15.Root.Fieldwork
