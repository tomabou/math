import NR15.Root.SeatOrder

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

def size (x : Desk) := 2*x.1
def receipt (x : Desk) := (ribbon x,order x,sheets x)

set_option maxHeartbeats 1600000 in
theorem quick_ribbon : Quick F size ribbon := by
  have j := Index.tabQuick (show Fixed F size by circuit)
    (show Fixed F (fun _ : Desk => ((0,false,0):Lamp)) by circuit)
    (show Fixed F (fun x : Desk × ℕ => lampAt x.1 x.2) by circuit)
  have a := Index.tabQuick (show Fixed F size by circuit)
    (show Fixed F (fun _ : Desk => false) by circuit)
    (show Fixed F (fun x : Desk × ℕ => active x.1 x.2) by circuit)
  have b := Index.tabQuick (show Fixed F size by circuit)
    (show Fixed F (fun _ : Desk => (0:ℕ)) by circuit)
    (show Fixed F (fun x : Desk × ℕ => floorAt x.1 x.2) by circuit)
  have c := Index.tabQuick (show Fixed F size by circuit)
    (show Fixed F (fun _ : Desk => (0:ℕ)) by circuit)
    (show Fixed F (fun x : Desk × ℕ => rootAt x.1 x.2) by circuit)
  have t := Index.tabQuick (show Fixed F (fun x : Desk => x.1) by circuit)
    (show Fixed F (fun _ : Desk => (0:ℕ)) by circuit)
    (show Fixed F (fun x : Desk × ℕ => twin x.1 x.2) by circuit)
  exact ((Quick.fixed size (by circuit)).pair j).pair ((a.pair b).pair
    (c.pair (Roll.gather t (fun _ => by unfold size; omega))))

theorem quick_order : Quick F (fun x : Desk => x.1) order :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Desk × ℕ => (x.1.1-1-x.2,twin x.1 (x.1.1-1-x.2))) by circuit)

theorem quick_sheets : Quick F (fun x : Desk => x.1) sheets :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Desk × ℕ => folder x.1 x.2) by circuit)

theorem quick_receipt : Quick F size receipt :=
  quick_ribbon.pair (Roll.gather (quick_order.pair quick_sheets) (fun _ => by unfold size; omega))

end NR15.Root.Seat
