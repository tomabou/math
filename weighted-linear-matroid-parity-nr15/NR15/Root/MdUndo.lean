import NR15.Root.MdRevealPaid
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
def unwrite (U : Frame F) (q : Piecewise F) (n i j : ℕ) : Stamp F :=
  let x := U.1 i j
  let p := pointAt q
  let changed := x + valueAt q n i * U.1 p j + valueAt q n j * U.1 i p
  (changed,0,false)

def retreat (n : ℕ) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (b m : Mem Bool) (k : ℕ) (U : Frame F) :=
  let s := field n κ b m L k
  patch U s.1 s.2 (unwrite U (window κ p₀ L k) n)

def untied (U : Frame F) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (k : ℕ) (b m : Mem Bool) (i j : Fin n) :=
  if b i.val && places κ (crown κ m L k) i.val && places κ (crown κ m L k) j.val then
    unwrite U (window κ p₀ L k) n i.val j.val
  else peek U i.val j.val

theorem retreated (U : Frame F) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (k : ℕ) (b m : Mem Bool) (i j : Fin n) :
    peek (retreat n κ p₀ L b m k U) i.val j.val = untied U κ p₀ L k b m i j := by
  exact painted U _ (g:=red κ b (crown κ m L k)) (h:=places κ (crown κ m L k)) i.isLt j.isLt


def Inside (κ : Replace.Packet F) (pick : ℕ → Prop) (K : Matrix (Fin n) (Fin n) F)
    (χ : Fin n → Bool) (V : Grid F) :=
  ∀ i j : Fin n, χ i = true → Shared κ pick i j → V i.val j.val = K i j

def Glare.reverse (x : Glare F) (k : ℕ) :=
  retreat x.width x.tape x.address x.strips x.dark x.low k

def Glare.back (x : Glare F) (k : ℕ) :=
  x.reverse (x.strips.1-(k+1))

def unwind (x : Glare F) (V : Grid F) :=
  (scan (blank V) x.back x.strips.1).1

def recover (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m : Mem Bool) (V : Grid F) :=
  unwind (levelData n κ p₀ (intervals κ.1 D m) b m) V

variable {U : Frame F} {c₀ : Mem Bool}

namespace Partition
variable (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
include z₀ h
local notation "piv" => tip (hi₀ k)
local notation "ω" => window κ p₀ L k
local notation "A₀" => through κ pick K (runAt L k)
local notation "B₀" => through κ pick K (runAt L (k+1))
local notation "now" => retreat n κ p₀ L c₀ m k U

theorem unpost (w : k < L.1) (v : Alt K) (i j : Fin n) :
    B₀ i j + u₂ k i * B₀ (piv) j + u₂ k j * B₀ i (piv) = A₀ i j := by
  have y := (z₀.proper h w).diag
  rw [pivot w] at y
  have u := (through_alt v κ pick (runAt L k)).diagonal (piv)
  rw [z₀.post h w v,z₀.post h w v,z₀.post h w v]
  simp only [changed,y,u]
  ring

theorem earlier_state (w : k < L.1) (v : Alt K)
    (g : ∀ t < κ.1, m t = true ↔ pick t)
    (c : ∀ i : Fin n, c₀ i.val = χ i)
    (q : Inside κ pick (B₀) χ U.1) :
    Inside κ pick (A₀) χ (now).1 := by
  intro i j r x
  change (peek (now) i.val j.val).1 = _
  rw [retreated,← z₀.unpost h w v i j,untied,c,r,Bool.true_and]
  split
  next a =>
    obtain ⟨s,t⟩ := (Bool.and_eq_true ..).mp a
    change U.1 i.val j.val + valueAt (ω) n i.val * U.1 (pointAt (ω)) j.val +
      valueAt (ω) n j.val * U.1 i.val (pointAt (ω)) = _
    have f := z₀.envelope h g w
    have y := f.above (h.proper (z₀.bound h w)).pivot
    have p : u₂ k i * U.1 (piv).val j.val = u₂ k i * B₀ (piv) j := by
      by_cases e : u₂ k i = 0
      · simp [e]
      have t₀ := (z₀.proper h w).color _ e
      rw [pivot w,r] at t₀
      exact congrArg (u₂ k i*·) (q _ _ t₀.symm ⟨_,f.bound,f.chosen,y,t⟩)
    rw [z₀.coeff h w,z₀.coeff h w,z₀.point_eq h w,q i j r x,p,
      q i (piv) r ⟨_,f.bound,f.chosen,s,y⟩]
  next a =>
    have f : ¬(i ∈ zone (hi₀ k) ∨ j ∈ zone (hi₀ k)) :=
      fun y => a ((Bool.and_eq_true ..).mpr ((z₀.envelope h g w).contains i j x y))
    have e (l : Fin n) (b : l ∉ zone (hi₀ k)) : u₂ k l = 0 := by
      by_contra b'
      have p := (z₀.proper h w).inside _ b'
      rw [Hull.mask w] at p
      exact b p
    rw [e i (fun a => f (.inl a)),e j (fun a => f (.inr a))]
    simp only [zero_mul,add_zero]
    exact q _ _ r x

theorem inside (v : Alt K)
    (g : ∀ t < κ.1, m t = true ↔ pick t)
    (c : ∀ i : Fin n, c₀ i.val = χ i)
    (b : Match.Lined χ (through κ pick K κ.1) R) :
    Inside κ pick K χ (unwind (levelData n κ p₀ L c₀ m) R) := by
  let x := levelData n κ p₀ L c₀ m
  let f := scan (blank R) x.back
  have y (k : ℕ) (d : k ≤ L.1) :
      Inside κ pick (through κ pick K (runAt L (L.1-k))) χ (f k).1 := by
    induction k with
    | zero =>
      rw [Nat.sub_zero,← z₀.prefix_eq h le_rfl v,z₀.root_eq h v]
      exact fun i j u _ => b i j u
    | succ k ih =>
      have u := ih (Nat.le_of_succ_le d)
      rw [show L.1-k = L.1-(k+1)+1 by omega] at u
      exact z₀.earlier_state h (show L.1-(k+1)<L.1 by omega) v g c u
  have t := y _ le_rfl
  rw [Nat.sub_self,runAt,ite_eq_left rfl,start_at] at t
  exact t

end Partition

theorem recovered (h : Raw n χ κ D p₀)
    (g : Picked κ.1 D pick m) (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Match.Lined χ (through κ pick K κ.1) R) :
    Inside κ pick K χ (recover n κ D p₀ b₀ m R) :=
  g.partition.inside h a g.reads c b

end NR15.Root.Slice
