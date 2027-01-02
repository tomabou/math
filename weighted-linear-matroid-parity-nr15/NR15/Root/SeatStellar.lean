import NR15.Root.SeatPerformed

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

variable (left : Fitted K owner ρ x y 2 lo L₁)
    (right : Fitted K owner ρ x y hi x.1 L₂)
    (z₁ : OrderedParts K owner n univ L₁ S)
    (z₂ : OrderedParts K owner n (S \ U) L₂ ∅)
    (sub : U ⊆ S)
    (wedge : Later K ((Section.second U j₀ : Section I F).W) (S \ U))
    (proper : U = univ → f j₀ ≠ 0)
    (inj : Function.Injective e)

include hub arm map₀ s₁ fill entire globalRules m₁ left right z₁ z₂ sub wedge proper
  away eq₀ inj

set_option maxHeartbeats 900000 in
theorem stellar : Highlight venue K owner ρ f G e clk lo tour rest₀ := by
  have a := entire.aligned
  obtain ⟨W,par⟩ := whole_parade (q₀:=q₀) entire globalRules
  have sp := par.spotted a.framed s₁ fill a.floor
  obtain ⟨D,H,p⟩ := left.watch a s₁ fill z₁ ⟨j₀,sub arm.star.mem⟩
    (watch_empty (w:=venue) a.framed)
  have d : Watch venue K owner ρ f lo (U ∪ (S \ U)) D H := by
    rwa [union_sdiff_of_subset sub]
  obtain ⟨Q,z⟩ := hub.stall a (q₀:=q₀) arm.star
  obtain ⟨W₁,t⟩ := right.parade (q₀:=q₀) a z₂ rfl
  have v := insulated s₁ left right z₁ z₂ sub
  have n := clocked (q₀:=q₀) a hub arm map₀ m₁ away eq₀ v inj
  have g := highlight (J₂:=earlier) a.framed sp s₁ fill d z proper disjoint_sdiff
    wedge t arm a.foot.outer (fun _ => hub_root a hub)
    (fun _ u _ b e => later_pin a hub u b e) n
  change Highlight _ _ _ _ _ _ _ _ _ _ (Net.inquire star₀ (twin x) ++ earlier) at g
  rw [transits,requests_app hub.valid.1 hub.valid.2.1] at g
  exact g

include grades cost pin tint

theorem performed : Featuring K owner f ρ G e χ x y q₀ lo hi := by
  have a := entire.aligned
  have t := stellar (q₀:=q₀) s₁ fill hub arm map₀ m₁ away eq₀ entire globalRules
    left right z₁ z₂ sub wedge proper inj
  exact ⟨clock_cut s₁ hub arm map₀ away eq₀,
    present s₁ fill m₁ entire globalRules pin tint grades cost t
      (hub.valid.1.trans hub.valid.2.1) hub.valid.2.2,
    t.later,drum_list hub arm map₀ m₁ away eq₀ inj,
    fun _ => marked a hub arm map₀ m₁ away eq₀ inj⟩

end NR15.Root.Seat
