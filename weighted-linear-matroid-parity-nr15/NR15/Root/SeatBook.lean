import NR15.Root.SeatPick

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


variable (seat : Seated K owner ρ x y a b l₀)
  (fit : Fitted K owner ρ x y a b L) (rules : OrderedParts K owner n S L ∅)
local notation "block₀" => tokens y a b
local notation "trial₀" => tickets y a b

variable (whole : Fitted K owner ρ x y a x.1 L)
  (full : Fitted K owner ρ x y 2 x.1 L)

open Schur
variable (s₁ : Stars K owner) (fill : Saturated K owner f)

variable {lo hi : ℕ} {g₁ : Stack} {o : Mem ℕ}

variable (hub : Seated K owner ρ x y lo hi (.second U j₀))
  (arm : Arms owner ρ U j₀ U₁)
  (map₀ : tickets y lo hi = U₁.map (rowArm F j₀))
  (m₁ : Marked e owner χ price a b pre x y)
  (away : j₀ ∉ G) (eq₀ : U = insert j₀ G)
local notation "rec₀" => drum x lo hi
local notation "clk" => times (drum x lo hi) (Prod.fst x-hi)
local notation "tour" => requests x hi (Prod.fst x)
local notation "star₀" => tokens y lo hi

variable (prot : Protected x y lo hi U)

variable {L₁ L₂ : List (Section I F)}
local notation "overview" => requests x lo hi
local notation "earlier" => requests x 2 lo
local notation "rest₀" => requests x 2 hi

variable (entire : Fitted K owner ρ x y 2 x.1 L)
    (globalRules : OrderedParts K owner n univ L ∅)
    (pin : ∃ q, End univ f q)
    (tint : Hubs.MonoRow (tonesAt χ price) q₀ f)
    (grades : Graded K χ Bool.not)
    (cost : Graded K price Neg.neg)

variable (store₀ : Stored K owner e χ v₁)

variable (r₀ : Ready (F:=F) e f L G d h) (probe : ∀ i, f₁ (e i) = f i)
  (pc₀ : pre.1.1 ≤ Loom.quota G * q) (pc₁ : pre.2.1 ≤ darkQuota χ G * q)
local notation "entry" => focus x v₁ d h
local notation "N₀" => Fintype.card I
local notation "limit₀" => (q+1+1600*(logFactor (Fintype.card I+1)+4+1))*TF.mass G χ

def book (x : Desk) (v : Seed F) (f : Mem F) (P : Leads F) (b lo hi : ℕ) :=
  album (ribbon x) lo hi v f P b (drum x lo hi) (times (drum x lo hi) (x.1-hi))
    (order x) (x.1-hi) (hi-2) (sheets x)

include s₁ fill m₁ entire globalRules pin tint grades cost store₀ probe pc₀ pc₁

set_option maxHeartbeats 1200000 in
theorem run_book (u : Featuring K owner f ρ G e χ x y q₀ lo hi) :
    ∃ out B t, (play F).Runs (book x v₁ f₁ pre b lo hi) out limit₀ ∧
      Tendered K owner f ρ G e χ price a pre B t out := by
  obtain ⟨p,W,d⟩ := u.show_
  have a := entire.aligned
  have z : Index.Presents (order x) 0 (tour ++ rest₀) := by
    have w := u.cut.width
    have l := u.cut.low
    rw [requests_app (by omega) u.cut.high]
    exact served a
  have q := pack_shape (q₀:=q₀) a u.cut (arena entire globalRules)
  have b₁ := play_album store₀ probe (m₁.reading a (q₀:=q₀)) a.framed
    (m₁.painted a tint grades cost) a.ribbon d z u.place q (m₁.unit a) u.slot u.names
    (cold _ _) (m₁.folders) pc₀ pc₁
  have v : (tour).length = x.1-hi := seq_len
  have n : (rest₀).length = hi-2 := by simp [requests,listing_len]
  rw [v,n] at b₁
  exact b₁

include r₀
theorem picked :
    ∃ out B t, (play F).Runs (book x v₁ f₁ pre b (entry).1 (entry).2) out limit₀ ∧
      Tendered K owner f ρ G e χ price a pre B t out :=
  run_book s₁ fill m₁ entire globalRules pin tint grades cost store₀ probe pc₀ pc₁
    (pick s₁ fill m₁ entire globalRules pin tint grades cost store₀ r₀)

end NR15.Root.Seat
