import NR15.Root.DisplaySecond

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

structure ArmLine (h : I → I) (ρ : I → ℕ) (S : Finset I) (x : I) (D : List I)
    (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (s : Stack) (paint : Mem Bool) : Prop where
  arms : Arms h ρ S x D
  live : 0 < D.length
  names : Seat.Refers ι s D
  color : ∀ l ∈ S, paint (ι l) = χ l
  distinct : Set.InjOn ι S
  room : 1 < m

variable (w : ArmLine h ρ S x D₁ ι χ m s paint)
include w
local notation "cur" => Gate.extent B
local notation "newE" => pinAt e S x D₁ (cur)
local notation "newR" => retag r _root_.id (cur)
local notation "pins" => pinPlace (cur) t b s (ι x) paint
local notation "pinY" => pinCard F (cur) s (ι x)
local notation "newB" => grow B (Prod.fst s) (pins)
local notation "newY" => write Y (cur) (Prod.fst s) (pinY)
local notation "lane" => zone B (Prod.fst s)

theorem ArmLine.valid : Pack K h ρ (.second S x) (lane) (newE) := by
  rw [zone,w.names.1]; exact second_pack w.arms w.live

theorem ArmLine.forms (u : i ∈ (lane)) :
    ∃ y ∈ S, y ≠ x ∧
      (newE) i = .second S x y ∧ yAt (cur) s i = ι y := by
  have p : i ∈ Ico (cur) ((cur)+D₁.length) := by rw [← w.names.1]; exact u
  have q := at_index w.arms p
  refine ⟨_,q.1,q.2,pin_at p,?_⟩
  rw [yAt,w.names.1]
  exact w.names.2 _ (slot_lt p)

theorem ArmLine.at_new (u : i ∈ (lane)) :
    (newR) i = i := retag_new (in_zone.mp u).1

theorem ArmLine.start (p : t+s.1 < b) :
    Starts B (pins) s.1 t b :=
  ⟨p,fun _ d => wall_low d,fun _ _ => rfl,fun _ d => ⟨le_rfl,(in_zone.mp d).1⟩⟩

theorem ArmLine.hide (d : i ∈ (lane)) (v : j ∈ (lane)) :
    Gate.gate (newB) j i = false := by
  refine Bool.eq_false_iff.mpr fun a => ?_
  obtain ⟨_,p,g⟩ := Gate.gate_iff.mp a
  have y := (Gate.existsAt_iff.mp g).2.1
  rw [Gate.born,Gate.born,grow_new d,grow_new v] at y
  exact (wall_strict (t:=t) p v).not_ge y

end NR15.Root.Display
