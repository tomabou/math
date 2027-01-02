import NR15.Root.MdEarliest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

abbrev Shots (F : Type) := Mem ℕ × Mem (Grid F)
abbrev Sight (F : Type) := (ℕ × Replace.Packet F × Mem ℕ × Layers) × Shots F

def shots (x : Work F) : Shots F := (x.pos, x.result)

def replay (z : Shots F) (k i j : ℕ) := z.2 k (z.1 i) (z.1 j)

def excerpt (x : Sight F) (k i j : ℕ) :=
  let val := replay x.2 k
  if k < x.1.2.2.2.1 then
    let q := window x.1.2.1 x.1.2.2.1 x.1.2.2.2 k
    let p := pointAt q
    val i j - earlier q x.1.1 i j * val p j - earlier q x.1.1 j i * val i p
  else val i j

def capture (n : ℕ) (κ : Replace.Packet F) (p : Mem ℕ) (L : Layers)
    (b : Mem Bool) (R : Grid F) : Sight F :=
  ((n,κ,p,L),shots (work n (compact n κ L p) b R))

def extract (n : ℕ) (κ : Replace.Packet F) (p : Mem ℕ) (L : Layers)
    (b : Mem Bool) (R : Grid F) (i j : ℕ) :=
  let γ := compact n κ L p
  excerpt (capture n κ p L b R) (locate γ (path γ i) j) i j

local notation "W₀" => work n (φ) b₀ R
local notation "result₀" => extract n κ p₀ L b₀ R
local notation "board" => viewed n (φ) b₀ R
local notation "A₀" => through κ pick K (runAt L k)
local notation "piv" => tip (hi₀ k)

theorem Meeting.flip (x : Meeting κ pick i j t) : Meeting κ pick j i t :=
  ⟨x.bound,x.chosen,x.right,x.left,fun _ b y d e => x.first _ b y e d⟩

namespace Partition
variable (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
    (u₀ : Match.Lined χ K R) (a₀ : Alt K) (c₁ : ∀ i, b₀ i.val = χ i)
include z₀ h u₀ a₀ c₁

theorem absent (r : χ i = true) (s : χ j = false) (q : ¬Shared κ pick i j) :
    result₀ i.val j.val = through κ pick K κ.1 i j := by
  have v := z₀.straight h
  have f := z₀.fallback (R:=R) (b₀:=b₀) h q
  unfold extract
  try dsimp only
  rw [Slice.found v f]
  have y := visible v u₀ a₀ c₁ r s f
  rw [z₀.root_eq h a₀] at y
  rw [excerpt]
  dsimp only [capture]
  simp only [lt_self_iff_false,if_false]
  exact y

theorem seen (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : Meeting κ pick i j t) (r : χ i = true) (s : χ j = false) :
    board k i.val j.val = A₀ i j := by
  have g := visible (z₀.straight h) u₀ a₀ c₁ r s (z₀.earliest h w a b u)
  rw [z₀.prefix_eq h w.le a₀] at g
  exact g

theorem hit (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : Meeting κ pick i j t) (r : χ i = true) (s : χ j = false) :
    result₀ i.val j.val = through κ pick K t i j := by
  let x := earlyRow κ L p₀ k i j
  let y := earlyRow κ L p₀ k j i
  have f := z₀.earliest (R:=R) (b₀:=b₀) h w a b u
  have l : x * board k (piv).val j.val = x * A₀ (piv) j := by
    by_cases e : x = 0
    · simp [e]
    have d : u₂ k i ≠ 0 := fun z => e (by simp [x,earlyRow,z])
    have c := (z₀.proper h w).color i d
    rw [pivot w,r] at c
    exact congrArg (x*·) (z₀.seen h u₀ a₀ c₁ w a b (z₀.along h w a b u e) c.symm s)
  have p : y * board k i.val (piv).val = y * A₀ i (piv) := by
    by_cases e : y = 0
    · simp [e]
    have d : u₂ k j ≠ 0 := fun z => e (by simp [y,earlyRow,z])
    have c := (z₀.proper h w).color j d
    rw [pivot w,s] at c
    exact congrArg (y*·) (z₀.seen h u₀ a₀ c₁ w a b
      (z₀.along h w a b u.flip e).flip r c.symm)
  unfold extract
  try dsimp only
  rw [Slice.found (z₀.straight h) f,z₀.contact h w a (Nat.le_succ_of_le b) a₀,
    z₀.old_first h w a b u.left u.right u.first,
    z₀.old_first h w a b u.right u.left u.flip.first]
  rw [excerpt]
  dsimp only [capture]
  simp only [w,if_true]
  try dsimp only
  rw [z₀.forecast h w,z₀.forecast h w,z₀.point_eq h w]
  change board k i.val j.val - x * board k (piv).val j.val - y * board k i.val (piv).val = _
  rw [l,p,z₀.seen h u₀ a₀ c₁ w a b u r s]
  rfl

theorem visible (u : Meeting κ pick i j t) (r : χ i = true) (s : χ j = false) :
    result₀ i.val j.val = through κ pick K t i j := by
  obtain ⟨k,w,a,b⟩ := z₀.covers h u.bound u.chosen
  exact z₀.hit h u₀ a₀ c₁ w a b u r s

end Partition

end NR15.Root.Slice
