import NR15.Root.SeatNames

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

def Protected (x : Desk) (y : Rows I F) (lo hi : ℕ) (U : Finset I) :=
  ∀ i ∈ Ico 2 x.1, i ∉ Ico lo hi → ∀ k ∈ U, (y i).1.1 k = 0 ∧ (y i).1.2 k = 0

variable (prot : Protected x y lo hi U)

include hub map₀
theorem gate_line (m : i ∈ Ico lo hi) :
    ∃ j, ∃ p : j < U₁.length, i = hi-1-j ∧ y i = rowArm F j₀ U₁[j] := by
  obtain ⟨l,t⟩ := mem_Ico.mp m
  have r : hi-1-i < U₁.length := by rw [← arm_length hub map₀]; omega
  refine ⟨_,r,by omega,?_⟩
  have d := arm_get hub map₀ r
  rwa [show hi-1-(hi-1-i)=i by omega] at d

include prot
theorem head_vanish (m : i ∈ posts) (r : k₀ ∈ U) (u : k₀ ≠ j₀) :
    (y i).1.1 k₀ = 0 := by
  by_cases t : i ∈ Ico lo hi
  · obtain ⟨j,p,e,d⟩ := gate_line hub map₀ t
    rw [d]
    exact Pi.single_eq_of_ne u _
  exact (prot _ m t _ r).1

include arm
theorem tail_vanish (m : i ∈ posts) {j : ℕ} (p : j < U₁.length)
    (w : i ≠ hi-1-j) : (y i).1.2 U₁[j] = 0 := by
  by_cases t : i ∈ Ico lo hi
  · obtain ⟨k,d,e,b⟩ := gate_line hub map₀ t
    rw [b]
    apply Pi.single_eq_of_ne
    intro a
    have eq : j = k := (arm_unique arm).getElem_inj_iff.mp a
    exact w (by omega)
  exact (prot _ m t _ ((arm.all _).mp (List.getElem_mem p)).1).2

include a₀
theorem arm_key (p : j < U₁.length) :
    Key (venue).vec (twin x (hi-1-j)) U₁[j] := by
  have n : j < hi-lo := by rw [arm_length hub map₀]; exact p
  have t := hub.via (i:=hi-1-j) (mem_Ico.mpr (by omega))
  constructor
  · exact (auxAt a₀ t).2.2.1.trans (congrArg (fun w => w.1.2) (arm_get hub map₀ p))
  intro i e
  obtain ⟨r,u⟩ := (arm.all _).mp (List.getElem_mem p)
  change vector x y i U₁[j] = 0
  unfold vector
  split
  · exact head_vanish hub map₀ prot (transit_iff.mp ‹_›) r u
  split
  · rename_i v
    simp only [pinAt,Bool.and_eq_true,decide_eq_true_eq] at v
    exact tail_vanish hub arm map₀ prot (transit_iff.mp v.1) p
      (fun h => e (v.2.symm.trans (congrArg _ h)))
  rfl

end NR15.Root.Seat
