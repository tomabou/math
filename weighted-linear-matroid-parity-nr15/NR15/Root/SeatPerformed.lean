import NR15.Root.SeatMark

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

def Performed (K : Matrix I I F) (owner : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (x : Desk) (y : Rows I F)
    (q : Bool × ℤ) (lo hi : ℕ) :=
  ∃ p W, Programmed K owner f ρ G e (times (drum x lo hi) (x.1-hi))
      ((rack x y q).R K f) ((rack x y q).V K f) ((rack x y q).X K f) ((rack x y q).D K f)
      (rack x y q).vec (rack x y q).label ((rack x y q).sheet K f)
      p (requests x hi x.1 ++ requests x 2 hi) W χ

structure Featuring (K : Matrix I I F) (owner : I → I) (f : I → F)
    (ρ : I → ℕ) (G : Finset I) (e : I → ℕ) (χ : I → Bool) (x : Desk)
    (y : Rows I F) (q : Bool × ℤ) (lo hi : ℕ) : Prop where
  cut : Cut x lo hi G.card
  show_ : Performed K owner f ρ G e χ x y q lo hi
  slot : ∀ k ∈ G, (requests x hi x.1).length ≤ times (drum x lo hi) (x.1-hi) (e k)
  names : Stack.Lists (drum x lo hi) (G.image e)
  place : ∀ k ∈ G,
    lo ≤ floorAt x (chair (order x) (times (drum x lo hi) (x.1-hi)) e k) ∧
    floorAt x (chair (order x) (times (drum x lo hi) (x.1-hi)) e k) < hi ∧
    x.1 ≤ chair (order x) (times (drum x lo hi) (x.1-hi)) e k

include entire globalRules

theorem arena : x.1 ≤ Fintype.card I+2 := by
  have t := (entire.bank globalRules).2
  rw [card_univ] at t
  omega

theorem whole_parade : ∃ W, Parade venue K owner ρ 2 univ (requests x 2 x.1) W :=
  entire.parade entire.aligned globalRules rfl

theorem overall : ((venue).pegs.image (venue).root).card ≤ Fintype.card I :=
  (entire.upper globalRules).trans_eq card_univ

include s₁ fill pin tint grades cost m₁

theorem base_program : Featuring K owner f ρ ∅ e χ x y q₀ x.1 x.1 := by
  have x₀ := entire.aligned
  refine ⟨⟨x₀.base,le_rfl,by simp,by simp,by simp⟩,?_,by simp,?_,by simp⟩
  · obtain ⟨W,d⟩ := whole_parade (q₀:=q₀) entire globalRules
    refine ⟨0,W,?_⟩
    rw [requests_app x₀.base le_rfl]
    exact d.ordinary x₀.framed (m₁.painted x₀ tint grades cost) s₁ fill x₀.floor
      (overall entire globalRules) pin e _
  simp [Stack.Lists,drum,RangeCheck.support]

theorem present (v : Highlight venue K owner ρ f G e clk lo tour rest₀)
    (p : 2 ≤ hi) (q : hi ≤ x.1) :
    Performed K owner f ρ G e χ x y q₀ lo hi := by
  have x₀ := entire.aligned
  obtain ⟨W,d⟩ := whole_parade (q₀:=q₀) entire globalRules
  rw [← requests_app p q] at d
  have h := v.common
  refine ⟨lo,W,d.program x₀.framed (m₁.painted x₀ tint grades cost) s₁ fill x₀.floor
    (overall entire globalRules) pin v.one ?_ v.slot v.inj⟩
  exact fun _ => ⟨(mem_inter.mp h).2,Sheet.inside h⟩

end NR15.Root.Seat
