import NR15.Root.SeatStellar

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

def seen (x : Desk) (v : Seed F) (d : Bool) (k i : ℕ) :=
  d && decide (1 < i) && decide (up v (outbound x i).1 = k)

def find (x : Desk) (v : Seed F) (d : Bool) (k : ℕ) :=
  scan (x.1,x.1) fun i w => if seen x v d k i then (head x i,limit x i) else w

def focus (x : Desk) (v : Seed F) (d : Bool) (k : ℕ) :=
  find x v d k x.1

theorem inactive (x : Desk) (v : Seed F) (k : ℕ) : focus x v false k = (x.1,x.1) := by
  suffices ∀ n, find x v false k n = (x.1,x.1) from this x.1
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [find,scan,seen,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ih

variable (store₀ : Stored K owner e χ v₁)
include store₀ m₁ hub arm map₀ prot

theorem matches_ (m : i < x.1) :
    seen x v₁ true (e j₀) i = true ↔ i ∈ Ico lo hi := by
  simp only [seen,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,u⟩
    have q : i ∈ posts := mem_Ico.mpr ⟨p,m⟩
    obtain ⟨k,w,y⟩ := (m₁.each i q).outside.axis
    rw [w] at u
    have g := store₀.inj ((store₀.index k).symm.trans u)
    by_contra a
    have z := (prot _ q a _ ((arm.star.2 k).mpr g)).2
    rw [y] at z
    simp [axis] at z
  intro p
  have q := hub.via p
  obtain ⟨j,h,t,w⟩ := gate_line hub map₀ p
  obtain ⟨k,y,d⟩ := (m₁.each i q).outside.axis
  rw [w] at d
  change axis F U₁[j] = axis F k at d
  have e₁ : k = U₁[j] := by
    by_contra n
    have s := congrFun d k
    simp [axis,n] at s
  refine ⟨(mem_Ico.mp q).1,?_⟩
  rw [y]
  exact (store₀.index k).trans (congrArg _ ((arm.star.2 k).mp
    (e₁ ▸ ((arm.all _).mp (List.getElem_mem h)).1)))

include s₁

theorem focused : focus x v₁ true (e j₀) = (lo,hi) := by
  have low : lo < hi := by
    obtain ⟨k,u,q⟩ := s₁.arms j₀
    rw [arm.star.1] at u q
    have m := (arm.all _).mpr ⟨(arm.star.2 k).mpr u,q⟩
    have h := List.length_pos_of_mem m
    rw [← arm_length hub map₀] at h
    omega
  have t := low.trans_le hub.valid.2.2
  suffices ∀ n, lo < n → n ≤ x.1 → find x v₁ true (e j₀) n = (lo,hi) from this x.1 t le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro p q
    rw [find,scan,←find]
    split
    · rename_i h
      obtain ⟨a,b,_⟩ := hub.vals ((matches_ hub arm map₀ m₁ prot store₀ q).mp h)
      exact Prod.ext a b
    rename_i h
    have y := mt (matches_ hub arm map₀ m₁ prot store₀ q).mpr h
    rw [mem_Ico] at y
    exact ih (by omega) (by omega)

end NR15.Root.Seat
