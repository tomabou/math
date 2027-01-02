import NR15.Root.SeatSortPay
import NR15.Root.SeatStar

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

variable {L L' : List (Section I F)} {A A' : Block I F}



open Schur
open NR15.Flag.Ordered.TF (emitted)
variable {B₀ : Wires.Result F} {C₀ : Wires.Flagged F} {P P₁ P₂ : Leads F}
  {i₀ : I} {ℓ : Lamp} {E : Sequence I F}

variable (s₁ : Stars K owner) (o₀ : AllOrNone owner T)
    {E₀ : Sequence T F} {q₁ : T → T → F} {out : Package F}
local notation "core" => Spine.owner o₀ (Stars.idem s₁)
local notation "raised" => List.map liftNote E₀

variable {r : Mem Bool} {p₁ : Mem ℤ}
  (less : ∀ j, e j < a)
  (code : ∀ k, r (e k) = χ k) (fee : ∀ k, p₁ (e k) = price k)

variable {l : Stack} {m₀ : Mem ℕ} {N : Finset ℕ}
open NR15.Flag.Merge (Source)

abbrev UnitArg := Pack × Mem Bool × Mem ℤ × ℕ
abbrev ChildArg (F : Type) := Package F × Mem Bool × Mem ℤ × ℕ

def prepare (F : Type) [Field F] (x : UnitArg) :=
  direct F x.2.1 x.2.2.1 x.1.2.2 x.2.2.2 x.1.2.1 x.1.1

def receive (x : ChildArg F) := compile x.1 x.2.1 x.2.2.1 x.2.2.2

theorem quick_unpack :
    Quick F (fun x : UnitArg × Stack => x.2.1)
      (fun x => star F x.1.2.1 x.1.2.2.1 x.1.1.2.2 x.1.2.2.2 x.2) := by
  have l := Index.tabQuick (show Fixed F (fun x : UnitArg × Stack => x.2.1) by circuit)
    (show Fixed F (fun _ : UnitArg × Stack => void) by circuit)
    (show Fixed F (fun x : (UnitArg × Stack) × ℕ =>
      ray x.1.1.2.1 x.1.1.2.2.1 x.1.1.1.2.2 (x.1.2.2 x.2)) by circuit)
  exact ((Quick.fixed _ (by circuit)).pair ((Quick.fixed _ (by circuit)).pair l)).pair
    (Quick.fixed _ (by circuit))

theorem quick_prepare : Quick F (fun x : UnitArg => cost x.1) (prepare F) := by
  let f := fun x : UnitArg => (x,index x.1)
  have v := Quick.bind (fun x : UnitArg => cost x.1) (show Fixed F (fun x : UnitArg => x.1)
    by circuit) quick_index (fun _ => rfl)
  have q : Quick F (fun x => cost x.1) f := (Quick.fixed _ (by circuit)).pair v
  exact Paid.seq q (quick_unpack.app (a:=f) (Quick.unit _) fun x =>
    le_trans (Nat.cast_le.mpr ((key_len x.1).trans (index_cost x.1)))
      (le_add_of_nonneg_right zero_le_one))

theorem quick_receive :
    Quick F (fun x : ChildArg F => Wires.len x.1.1.1) receive := by
  have l := Index.tabQuick
    (show Fixed F (fun x : ChildArg F => Wires.len x.1.1.1) by circuit)
    (show Fixed F (fun _ : ChildArg F => void) by circuit)
    (show Fixed F (fun x : ChildArg F × ℕ =>
      unitRow x.1.1.1 (lampAtName x.1.2.1 x.1.2.2.1 x.1.2.2.2) x.2) by circuit)
  exact ((Quick.fixed _ (by circuit)).pair ((Quick.fixed _ (by circuit)).pair l)).pair
    (Quick.fixed _ (by circuit))

end NR15.Root.Seat
