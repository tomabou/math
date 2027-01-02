import NR15.Root.SeatFocus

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
def Heavy (L : List (Section I F)) (j : I) (G : Finset I) :=
  (.second (insert j G) j : Section I F) ∈ L

def Ready (e : I → ℕ) (f : I → F)
    (L : List (Section I F)) (G : Finset I) (d : Bool) (k : ℕ) :=
  if d then ∃ j, k = e j ∧ j ∉ G ∧ Heavy L j G ∧ (insert j G = univ → f j ≠ 0)
  else G = ∅

local notation "entry" => focus x v₁ d h

include store₀ s₁ fill m₁ entire globalRules pin tint grades cost

set_option maxHeartbeats 1600000 in
theorem pick (heavy : Ready (F:=F) e f L G d h) :
    Featuring K owner f ρ G e χ x y q₀ (entry).1 (entry).2 := by
  cases d
  · rw [inactive]
    change G = ∅ at heavy
    subst G
    exact base_program s₁ fill m₁ entire globalRules pin tint grades cost
  simp only [Ready,ite_true] at heavy
  obtain ⟨j,rfl,z,v,pr⟩ := heavy
  unfold Heavy at v
  obtain ⟨A,B,rfl⟩ := List.append_of_mem v
  obtain ⟨lo,t,u⟩ := split_fit entire
  obtain ⟨S,w,g⟩ := split_rules globalRules
  cases u with
  | @cons _ hi _ _ _ do₀ e₀ =>
    cases g with
    | cons c p _ _ l r =>
      obtain ⟨d,m,t₀⟩ := unit_data do₀.type
      have q := insulated s₁ t e₀ w r p
      rw [focused s₁ do₀ m t₀ m₁ q store₀]
      exact performed s₁ fill do₀ m t₀ m₁ z rfl entire globalRules pin tint grades cost
        t e₀ w r p l pr store₀.inj

end NR15.Root.Seat
