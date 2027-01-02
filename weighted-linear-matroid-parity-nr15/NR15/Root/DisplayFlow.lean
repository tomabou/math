import NR15.Root.DisplayPanel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool} {h₀ : ℕ → Finset I → Prop} {p q Z : ℕ}

variable (v : Panel ι χ m z e R V r B)
  (d : Printed K W ι χ m (Gate.extent B) z D)
  (w : Ground W e R V)
include v d w

theorem Panel.wire (b : j ∈ V) (n : r j ≠ j) :
    Pulse R r (r j) (Gate.axis B D (r j)) := by
  have v₀ := v.echo _ b n
  have z (i : ℕ) (t : i ∈ R) : Gate.axis B D (r j) (r i) = 0 := by
    rw [Gate.axis,v.out _ t,v₀.1]
    rw [d.relay _ (w.out _ t) _ (Nat.le_add_right _ _) v₀.2.2]
    split <;> rfl
  refine ⟨?_,z⟩
  intro i t
  by_cases p : r i = i
  · rw [p,ite_eq_right (show i ≠ r j by
      intro e; exact v.free _ (v.sub b) n (e ▸ t)),← z i t,p]
  have h := (Gate.row.mp (v.active (lift t))).1
  rw [Gate.axis,(v.proxy _ t p).1,v₀.1,d.mock _ h]
  by_cases f : r i = r j
  · rw [← f,v.feed _ t p]; simp
  simp [f,Ne.symm f]

theorem Panel.blank (u : j ∈ V) (t : i ∈ R) (n : r i ≠ i) :
    Gate.axis B D j i = 0 := by
  have h := (Gate.row.mp (v.active (lift t))).1
  have a := (v.echo _ (v.transit _ t n) n).2.2
  have x := (v.input _ u).separate (fun _ m => d.scope _ (w.input _ u m))
    (Nat.le_add_right _ _) a
  rw [Gate.axis,(v.proxy _ t n).1,d.mock _ h,ite_eq_right x]
  split <;> rfl

theorem Panel.access (u : j ∈ V) (t : i ∈ R) :
    Port.access D (Gate.outgoing B (r i)) (Gate.incoming B j) =
      K (Hall.out e i) ⬝ᵥ incoming e j := by
  rw [v.out _ t]
  exact d.value _ (w.out _ t) (v.input _ u) (w.input _ u)

theorem Panel.copy (u : j ∈ V) (t : i ∈ R) :
    Gate.axis B D j (r i) = upper (logical K e (incoming e)) j i := by
  by_cases n : i < j
  · rw [Gate.axis,upper,ite_eq_left n,logical,Tilt.col,patchRow]
    by_cases h : (e i).area = (e j).area
    · rw [v.mask i t j u h,ite_eq_left h,zero_dotProduct]
      rfl
    rw [v.before i t j u n h,ite_eq_right h,ite_eq_left rfl,v.access d w u t]
  rw [upper,ite_eq_right n]
  exact Gate.triangle B D _ (v.pure (more u)) _ (v.active (lift t))
    ((not_lt.mp n).trans (v.late _ t))

theorem Panel.table :
    Table R V r (upper (logical K e (incoming e))) (Gate.axis B D) :=
  ⟨v.toPlaces,fun _ y => ⟨fun _ t => v.copy d w y t,fun _ t n => v.blank d w y t n⟩,
    fun _ y => v.wire d w y⟩

end NR15.Root.Display
