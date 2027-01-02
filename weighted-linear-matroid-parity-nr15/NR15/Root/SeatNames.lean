import NR15.Root.SeatClock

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

theorem unit_data (u : Typed K owner ρ (.second U j₀) A) :
    ∃ l, Arms owner ρ U j₀ l ∧ A = l.map (rowArm F j₀) := by
  cases u with
  | star d => exact ⟨_,d,rfl⟩

include arm away eq₀
theorem peer : k₀ ∈ G ↔ k₀ ∈ U₁ := by
  rw [arm.all,eq₀,mem_insert]
  grind

theorem extent : U₁.length = G.card := by
  have t := arm_size arm
  rw [eq₀,card_insert_of_notMem away] at t
  omega

omit away eq₀
include hub map₀
omit arm in
theorem arm_length : hi-lo = U₁.length := by
  simpa [tickets,listing_len] using congrArg List.length map₀

omit arm in
theorem arm_get (m : i < U₁.length) : y (hi-1-i) = rowArm F j₀ U₁[i] := by
  have t : i < (listing lo hi).length := by rwa [listing_len,arm_length hub map₀]
  have p := congrArg (fun w : Block I F => w[i]?) map₀
  rw [tickets,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem t,
    List.getElem?_eq_getElem m,listing_get hub.valid.2.1] at p
  exact Option.some.inj p

include m₁
omit arm in
theorem clock_get (m : i < U₁.length) :
    (rec₀).2 i = e U₁[i] := by
  have t : i < hi-lo := by rwa [arm_length hub map₀]
  have q : hi-1-i ∈ Ico lo hi := mem_Ico.mpr (by omega)
  obtain ⟨k,u,d⟩ := (m₁.each _ (hub.via q)).outside.axis
  rw [arm_get hub map₀ m] at d
  change axis F U₁[i] = axis F k at d
  have r : k = U₁[i] := by
    by_contra v
    have j := congrFun d k
    simp [axis,v] at j
  dsimp only [drum]
  rw [tab_in _ _ t,u,r]

include away eq₀
theorem drum_list (inject : Function.Injective e) : Stack.Lists rec₀ (G.image e) := by
  have h := arm_length hub map₀
  have d : (rec₀).1 = U₁.length := h
  constructor
  · ext i
    constructor
    · intro m
      obtain ⟨j,q,rfl⟩ := mem_image.mp m
      have u := (mem_range.mp q).trans_eq d
      rw [clock_get hub map₀ m₁ u]
      exact mem_image_of_mem _ ((peer arm away eq₀).mpr (List.getElem_mem u))
    intro m
    obtain ⟨k,p,rfl⟩ := mem_image.mp m
    obtain ⟨j,q,rfl⟩ := List.mem_iff_getElem.mp ((peer arm away eq₀).mp p)
    exact mem_image.mpr ⟨j,mem_range.mpr (q.trans_eq d.symm),clock_get hub map₀ m₁ q⟩
  exact d.trans ((extent arm away eq₀).trans (card_image_of_injective _ inject).symm)

end NR15.Root.Seat
