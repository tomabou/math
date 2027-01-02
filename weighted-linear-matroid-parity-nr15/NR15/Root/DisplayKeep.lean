import NR15.Root.DisplayTransfer
import NR15.Root.DisplayRename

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

variable {B' : Gate.Board} {D' : Port.Factors F} {mask : Mem Bool}

theorem preserves (a : R ⊆ Gate.rows B) (b : R ⊆ Gate.rows C)
    (d : Gate.sources C = Gate.sources B)
    (r : ∀ i ∈ R, C.2.2 i = B.2.2 i) :
    Preserves B C R := by
  have t (i : ℕ) (v : i ∈ R) : i ∈ Gate.cols C ↔ i ∈ Gate.cols B := by
    rw [Gate.col,Gate.col,d,and_iff_right (a v),and_iff_right (b v)]
  refine ⟨b,d,fun i h => congrArg Prod.fst (r _ h),?_,?_⟩
  · intro i u; rw [Gate.family,Gate.family,r _ u]
  intro i u j v
  apply Bool.eq_iff_iff.mpr
  rw [Gate.gate_iff,Gate.gate_iff,t _ u,Gate.existsAt_iff,Gate.existsAt_iff,
    and_iff_right (a v),and_iff_right (b v),Gate.born,Gate.born,Gate.born,Gate.born,
    Gate.expiry,Gate.expiry,r _ u,r _ v]

theorem Preserves.keep (a : R ⊆ Gate.rows B) (b : R ⊆ Gate.rows (Gate.keep B mask)) :
    Preserves B (Gate.keep B mask) R := preserves a b rfl (fun _ _ => rfl)

theorem Preserves.trans (u : Preserves B C R) (v : Preserves C B' R) :
    Preserves B B' R :=
  ⟨v.active,v.cut.trans u.cut,fun _ h => (v.names _ h).trans (u.names _ h),
    fun _ h => (v.family _ h).trans (u.family _ h),
    fun _ h _ p => (v.gate _ h _ p).trans (u.gate _ h _ p)⟩

theorem Preserves.sub (u : Preserves B C R) (v : H ⊆ R) : Preserves B C H :=
  ⟨v.trans u.active,u.cut,fun _ h => u.names _ (v h),fun _ h => u.family _ (v h),
    fun _ h _ p => u.gate _ (v h) _ (v p)⟩

end NR15.Root.Display
