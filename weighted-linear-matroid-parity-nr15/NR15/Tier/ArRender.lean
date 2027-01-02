import NR15.Tier.ArSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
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
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

open NR53.Skew

def text (κ : Replace.Packet F) (L : Layers) (k : ℕ) : Replace.Directive :=
  let a := κ.2.1.2 (start L k)
  let b := κ.2.1.2 (stop L k)
  (b.1,fun _ => 0,a.2.2.1,b.2.2.1+b.2.2.2.1-a.2.2.1,b.2.2.2.2)

def address (n : ℕ) (L : Layers) (p : Mem ℕ) (k i : ℕ) := p (block L k*n+i)

def read (n : ℕ) (κ : Replace.Packet F) (L : Layers) (p : Mem ℕ) (k i : ℕ) :=
  let a := address n L p k i
  if decide (i = point κ (stop L k)) then 1
  else if decide (start L k ≤ a) && decide (a ≤ stop L k) then κ.2.2 a i else 0

def compact (n : ℕ) (κ : Replace.Packet F) (L : Layers) (p : Mem ℕ) : Replace.Packet F :=
  (L.1,(n,tab (0,fun _ => 0,0,0,fun _ => false) L.1 (text κ L)),
    rectangle L.1 n (read n κ L p))


local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))

local notation "loc" => address n L p₀

theorem header (b : k < L.1) :
    (φ).2.1.2 k = text κ L k := tab_in (0,fun _ => 0,0,0,fun _ => false) (text κ L) b

theorem pivot (w : k < L.1) : ax k = tip (hi₀ k) := by
  have e : ((φ).2.1.2 k).1 = (κ.2.1.2 (hi₀ k)).1 := by rw [header w]; rfl
  simp only [Old.pin,e]

theorem mask (w : k < L.1) : place k = zone (hi₀ k) := by
  ext i
  change ((φ).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [header w]
  rfl

theorem start_fee (w : k < L.1) : begin₀ k = costOf (lo₀ k) := by
  change ((φ).2.1.2 k).2.2.1 = _
  rw [header w];rfl

theorem span (w : k < L.1) : slot k = costOf (hi₀ k) + wt (hi₀ k) - costOf (lo₀ k) := by
  change ((φ).2.1.2 k).2.2.2.1 = _
  rw [header w];rfl

theorem entry (w : k < L.1) (i : Fin n) : (Λ).col k i = read n κ L p₀ k i.val := by
  change rectangle L.1 n (rectangle L.1 n _) k i.val = _
  rw [rectangle_in _ w i.isLt,rectangle_in _ w i.isLt]

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem peak (w : k < L.1) : (Λ).col k (ax k) = 1 := by
  rw [entry w,read,h.axis (z₀.bound h w),pivot w]
  simp

theorem chosen (w : k < L.1) : Reel.flagged (φ) μ k := by
  unfold Reel.flagged
  rw [mask w]
  exact (z₀.last w).2.2.1

theorem source_eq (w : k < L.1) (i : Fin n) (r : i ≠ tip (hi₀ k)) :
    u₂ k i = if lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k
      then κ.2.2 (loc k i.val) i.val else 0 := by
  have p : i.val ≠ (tip (hi₀ k)).val := fun v => r (Fin.ext v)
  rw [Old.delta,offset,entry w,read,h.axis (z₀.bound h w),pivot w]
  simp [p,axis,Ne.symm r]

theorem present (w : k < L.1) (e : u₂ k i ≠ 0) :
    lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k ∧ u₁ (loc k i.val) i = u₂ k i := by
  have r : i ≠ tip (hi₀ k) := by
    intro p
    rw [← pivot (p₀:=p₀) w] at p
    exact e (by rw [p];exact Old.column_off (z₀.peak h w))
  have f := z₀.source_eq h w i r
  rw [f] at e
  split at e
  next y =>
    have c := (z₀.intervals h w y.1 y.2 le_rfl).1
    have l := y.2.trans_lt (z₀.bound h w)
    have j : (Γ).col (loc k i.val) i = κ.2.2 (loc k i.val) i.val := rectangle_in _ l i.isLt
    refine ⟨y.1,y.2,?_⟩
    rw [f,ite_eq_left y,Old.delta,offset,c,j]
    simp [axis,Ne.symm r]
  exact (e rfl).elim

theorem proper (w : k < L.1) : Proper n d (φ) k := by
  have e := h.proper (z₀.bound h w)
  refine ⟨?_,?_,Old.column_off (z₀.peak h w),?_,?_⟩
  · rw [header w,pivot w]
    exact e.addr
  · rw [mask w,pivot w]
    exact e.pivot
  · intro i f
    obtain ⟨u,v,p⟩ := z₀.present h w f
    rw [mask w]
    exact (z₀.intervals h w u v le_rfl).2
      ((h.proper (v.trans_lt (z₀.bound h w))).inside _ (p.trans_ne f))
  intro i f
  obtain ⟨u,v,p⟩ := z₀.present h w f
  rw [pivot w,← (z₀.intervals h w u v le_rfl).1]
  exact (h.proper (v.trans_lt (z₀.bound h w))).color _ (p.trans_ne f)

theorem valid : Orderly n (φ) := by
  constructor
  · intro k w
    have b := z₀.proper h (show k < L.1 from w)
    exact NR15.Log.block_change _ b.pivot b.inside
  · intro k l v w
    change l < L.1 at w
    rw [mask w,mask (v.trans w)]
    exact h.ordered.monotone _ _ ((z₀.ordered h v w).trans_le (z₀.nonempty l w)) (z₀.bound h w)
  intro k w
  exact change_unit (z₀.proper h w).diag

end Layered
end NR15.Hull

