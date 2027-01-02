import NR15.Root.DisplayJoinGrow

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

variable {s : Stack}

def stopAt (B : Gate.Board) (t i : ℕ) : Gate.Place :=
  let p := B.2.2 i
  (p.1,p.2.1,p.2.2.1,t+1)

def retire (B : Gate.Board) (s : Stack) (t : ℕ) : Gate.Board :=
  (B.1,B.2.1,Stack.spread s B.2.2 (stopAt B t))

theorem quick_retire :
    Quick F (fun x : Gate.Board × Stack × ℕ => x.2.1.1)
      (fun x => retire x.1 x.2.1 x.2.2) := by
  let X := Gate.Board × Stack × ℕ
  let step := fun x : (X × ℕ) × Mem Gate.Place =>
    let i := x.1.1.2.1.2 x.1.2
    store x.2 i (stopAt x.1.1.1 x.1.1.2.2 i)
  refine Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair (Quick.fixed _ (by circuit)) ?_)
  exact Quick.loop (s:=fun x n =>
      Stack.fill x.2.1 x.1.2.2 (stopAt x.1 x.2.2) n)
    (n:=fun x : X => x.2.1.1) (b:=fun x : X => x.2.1.1) (F:=F) (r:=step) (d:=fun _ => 0) (by circuit) (Quick.fixed _ (by circuit))
    (Quick.fixed _ (by unfold step; circuit)) (fun _ _ _ => rfl) (fun _ => by simp)

local notation "past" => retire B s t

@[simp] theorem retire_rows : Gate.rows past = Gate.rows B := rfl
@[simp] theorem retire_cols : Gate.cols past = Gate.cols B := rfl
@[simp] theorem retire_extent : Gate.extent past = Gate.extent B := rfl
@[simp] theorem retire_sources : Gate.sources past = Gate.sources B := rfl

theorem retire_at :
    (past).2.2 i = if i ∈ support s then stopAt B t i else B.2.2 i :=
  Stack.fill_get

theorem retire_names :
    ((past).2.2 i).1 = (B.2.2 i).1 ∧ Gate.family past i = Gate.family B i ∧
    Gate.born past i = Gate.born B i ∧ Gate.expiry past i =
      if i ∈ support s then t+1 else Gate.expiry B i := by
  simp only [Gate.family,Gate.born,Gate.expiry,retire_at]
  split <;> simp [stopAt]

end NR15.Root.Display
