import NR15.Root.SeatInked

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

variable {x' : Desk} {y' : Rows I F} {v₀ : Batch F}
  (entry : Admitted K owner ρ e χ price b l₀ A v₀)

local notation "nx" => raisedDesk x v₀
local notation "ny" => higher y (Prod.fst x) A

variable (prior : Marked e owner χ price a b P x y)

variable {k₁ k₂ k₃ : Kit F}

abbrev Paper (F : Type) := Kit F × Batch F

def volume (s : Paper F) := s.2.1.2.1 + s.2.2.2.1.1 + s.2.2.2.2.1

theorem quick_cells : Quick F (fun x : Paper F => x.2.1.2.1)
    (fun x => (raisedDesk x.1.1 x.2).2) := by
  exact payScan (by circuit) (by circuit)
    (show Fixed F (fun z : (Paper F × ℕ) × Mem Cell =>
      store z.2 (z.1.1.1.1.1+z.1.2)
        (item z.1.1.1.1.1 z.1.1.2 (z.1.1.2.1.2.1-1-z.1.2))) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_accept : Quick F volume (fun x : Paper F => accept x.1 x.2) := by
  have c := Quick.unit (volume (F:=F))
  let t := fun s : Paper F => (volume s:ℝ)+1
  have x := Paid.input (F:=F) (a:=fun s : Paper F => s) (T:=t)
  have d := paid_joined x.fst.snd.snd.fst x.snd.snd.snd.fst c fun i =>
    le_trans (Nat.cast_le.mpr (show i.2.2.2.1.1 ≤ volume i by unfold volume; omega))
      (le_add_of_nonneg_right zero_le_one)
  have v := paid_joined x.fst.snd.snd.snd x.snd.snd.snd.snd c fun i =>
    le_trans (Nat.cast_le.mpr (show i.2.2.2.2.1 ≤ volume i by unfold volume; omega))
      (le_add_of_nonneg_right zero_le_one)
  have b := Roll.gather (quick_cells (F:=F))
    (c:=volume) (fun i => by unfold volume; omega)
  exact ((Quick.fixed _ (by circuit)).pair b).pair (x.snd.snd.fst.pair (d.pair v))

end NR15.Root.Seat
