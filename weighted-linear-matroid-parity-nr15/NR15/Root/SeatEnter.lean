import NR15.Root.SeatBook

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

abbrev Station (F : Type) := (Desk × Seed F) × (Mem F × Leads F) × ℕ × Bool × ℕ
abbrev Rec := (Strip × Mem (ℕ × ℕ) × Mem Stack)
abbrev Studio (F : Type) := ((Station F × (ℕ × ℕ)) × Rec) × Stack × Mem ℕ

def station (x : Desk) (v : Seed F) (f : Mem F) (P : Leads F) (b : ℕ) (d : Bool) (h : ℕ) :
    Station F := ((x,v),(f,P),b,d,h)

def survey (v : Station F) := focus v.1.1 v.1.2 v.2.2.2.1 v.2.2.2.2

def stage (v : Studio F) : Album F :=
  let x := v.1.1.1
  let width := x.1.1.1
  let lo := v.1.1.2.1
  let hi := v.1.1.2.2
  album v.1.2.1 lo hi x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 v.2.1 v.2.2 v.1.2.2.1
    (width-hi) (hi-2) v.1.2.2.2

theorem quick_survey : Quick F (fun x : Station F => x.1.1.1) survey := by
  exact payScan (by circuit) (by circuit)
    (show Fixed F (fun x : (Station F × ℕ) × ℕ × ℕ =>
      if seen x.1.1.1.1 x.1.1.1.2 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2 then
        (head x.1.1.1.1 x.1.2,limit x.1.1.1.1 x.1.2) else x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

def enter (F : Type) [Field F] [DecidableEq F] : Job F (Station F) (Package F) :=
  ((Job.fast _ survey quick_survey).along id (by circuit)).seq <|
    ((Job.fast size receipt quick_receipt).along (fun x => x.1.1.1) (by circuit)).seq <|
      ((Job.fast work ask quick_ask).along (fun x => (x.1.1.1.1,x.1.2)) (by circuit)).seq <|
        (Job.step stage (by circuit)).seq (play F)

theorem enter_run {v : Station F} {out : Package F}
    (step : (play F).Runs (book v.1.1 v.1.2 v.2.1.1 v.2.1.2 v.2.2.1
      (survey v).1 (survey v).2) out n)
    (q : (survey v).2 ≤ v.1.1.1) (m : 2*v.1.1.1+1 ≤ n) : (enter F).Runs v out n := by
  let z := (v,survey v)
  let y := (z,receipt v.1.1)
  let t := (y,ask (v.1.1,z.2))
  refine ⟨z,⟨rfl,rfl,?_⟩,y,⟨rfl,rfl,m⟩,t,⟨rfl,rfl,?_⟩,stage t,⟨rfl,by omega⟩,step⟩
  · change v.1.1.1+1 ≤ n
    omega
  change (survey v).2 - (survey v).1+1 ≤ n
  omega

include s₁ fill m₁ entire globalRules pin tint grades cost store₀ probe pc₀ pc₁ r₀

set_option maxHeartbeats 900000 in
theorem enter_ok :
    ∃ out B t, (enter F).Runs (station x v₁ f₁ pre b d h) out limit₀ ∧
      Tendered K owner f ρ G e χ price a pre B t out := by
  have p := pick s₁ fill m₁ entire globalRules pin tint grades cost store₀ r₀
  obtain ⟨out,B,t,u,v⟩ := run_book s₁ fill m₁ entire globalRules pin tint grades cost
    store₀ probe pc₀ pc₁ p
  have l := arena entire globalRules
  have y : N₀+1 ≤ TF.mass G χ :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  refine ⟨out,B,t,enter_run u p.cut.high ?_,v⟩
  change 2*x.1+1 ≤ _
  apply le_trans _ (Nat.mul_le_mul_left _ y)
  ring_nf
  omega

end NR15.Root.Seat
