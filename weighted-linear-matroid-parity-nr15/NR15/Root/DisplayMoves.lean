import NR15.Root.DisplayChange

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
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

variable {M : Matrix I I F} {h' δ : I → I} {A₀ T₀ Z₀ : Finset I}
  {ends : Bool → I}

variable (w : Force K M h h' ρ δ S U T₀ Z₀ R V e ends P H ι χ m z r B Y G l t n s)
include w
local notation "motor" => rotor B Y G l t n (tags Y s)
local notation "rest" => survivors T₀ e P R V ∩ H
local notation "keepV" => retained T₀ e P V ∩ H
local notation "cur" => current h' T₀ e P

variable (hz : z'.1 = z.1)
  (hd : Printed M Z₀ ι χ m l z' D)

variable {D₀ : Port.Factors F} {a₀ b₀ : Col F} {Y₀ : Columns F} {mask : Mem Bool}
  (u₀ : Slice R V (logical K e (incoming e)) (terminal K e (ends true)) (terminal K e (ends false))
    (Gate.rows B) (Gate.cols B) (Gate.axis B D₀) a₀ b₀ H r)
include hz hd

theorem Force.table :
    Pipe.Table (rest) (keepV) r
      (Pipe.upper (afterTable M h' T₀ e P)) (Gate.axis (steer motor) D) :=
  (w.reset hz).table hd w.ground

include u₀

theorem Force.moves (d : Written P (rest) r (echo K e ends P) Y₀) (b : Gate.Legal B D₀) :
    Gate.Moves B D₀ (steer motor) D a₀ b₀ (plus r P) (rewired T₀ e P V)
      (Pipe.turn (Gate.axis B D₀) (redirected K T₀ e P V) (rewired T₀ e P V)) Y₀ :=
  w.toPassage.apply u₀ (w.change hz hd) (w.table hz hd) w.keys d b

theorem Force.live (d : Gate.Settled (steer motor) D mask) :
    let C := Gate.keep (steer motor) mask
    ∃ J, Fired M h' T₀ e P R V J ∧ J ⊆ H ∧ Gate.rows C = plus r J ∧
      Panel ι χ m z' cur J (retained T₀ e P V ∩ J) r C ∧
      Labels ι χ m cur J r C (record motor) := by
  obtain ⟨J,f,g,q⟩ := w.toPassage.after_live u₀ (w.change hz hd) (w.table hz hd) d
  have sub : J ⊆ (rest) := subset_inter f.sub g
  have a := Preserves.keep (show plus r J ⊆ Gate.rows (steer motor) by
    rw [w.rows]; exact mono sub) q.symm.subset
  have h := ((w.reset hz).restrict sub).transfer a
  have y : (keepV) ∩ J = retained T₀ e P V ∩ J := by
    rw [inter_assoc,inter_eq_right.mpr g]
  rw [y] at h
  exact ⟨J,f,g,q,h,(w.label_next.restrict sub).transfer a (fun _ _ => rfl)⟩


end NR15.Root.Display
