import NR15.Tier.SbDrive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

variable {e : Bool} {X Y : Grid F}
open NR53.Skew NR15.Handoff

variable {s : Ids} {w : Mem ℤ}

def cursor (s : Ids) (e : Bool) (j : ℕ) := s.2 (Height.pos e s.1 j)

def feeBand (κ : Replace.Packet F) (w : Mem ℤ) (k : ℕ) :=
  let q := (κ.2.1.2 k).2.2.1 + w k
  (q,q+2*(κ.2.1.2 k).2.2.2.1)

def frame (κ : Replace.Packet F) (w : Mem ℤ) (s : Ids) (H a b : ℕ) (e : Bool)
    (X : Grid F) : Shear.Chart F :=
  (((a,b),s.1,H),
    (tab 0 s.1 fun j => anchor κ a (cursor s e j),
      rectangle a s.1 fun i j => gain e (raw κ (cursor s e j) i)),
    ((fun _ => 0),tab (0,0) s.1 fun j => feeBand κ w (cursor s e j)),X)

local notation "χ₀" => frame κ w s H a b e X
local notation "iAt" => cursor s e


theorem seat (j : ℕ) (r : j < s.1) :
    Shear.tip (χ₀) j = anchor κ a (iAt j) := tab_in 0 (fun u => anchor κ a (cursor s e u)) r

theorem value (i j : ℕ) (u₀ : i < a) (v₀ : j < s.1) :
    Shear.coef (χ₀) i j = gain e (raw κ (iAt j) i) := rectangle_in (fun i j => gain e (raw κ (cursor s e j) i)) u₀ v₀

theorem band_at (j : ℕ) (r : j < s.1) :
    Shear.bands (χ₀) j = Height.band (Γ) w (iAt j) := by
  change (tab (0,0) s.1 fun l => feeBand κ w (iAt l)) j = _
  rw [tab_in _ _ r]
  rfl

theorem sitting (v₀ : 0 < a) (j : ℕ) (r : j < s.1) :
    Shear.tip (χ₀) j < a := by
  rw [seat _ r,anchor]
  split
  · next p => exact of_decide_eq_true p
  exact v₀

theorem exact_seat (v₀ : k < s.1) (a₀ : (Old.pin n κ (iAt k)).val < a)
    (u₀ : Proper n d κ (iAt k)) :
    Shear.tip (χ₀) k = (Old.pin n κ (iAt k)).val := by
  rw [seat _ v₀,anchor,u₀.point_eq,ite_eq_left (decide_eq_true a₀)]

def axisAt (n : ℕ) [NeZero n] (i : ℕ) : Fin n :=
  if h : i < n then ⟨i,h⟩ else 0

theorem axisAt_eq (h : k < n) : (axisAt n k).val = k := by
  rw [axisAt,dite_eq_left h]

structure Panel (n d a : ℕ) [NeZero n] (κ : Replace.Packet F) (s : Ids) : Prop where
  live : 0 < a
  rows : a ≤ n
  kind : a = n ∨ a = d
  valid : ∀ i < s.1, s.2 i < κ.1
  proper : ∀ i < s.1, Proper n d κ (s.2 i)

namespace Panel
variable (p : Panel n d a κ s)
include p

theorem access (e : Bool) (v₀ : k < s.1) :
    cursor s e k < κ.1 ∧ Proper n d κ (cursor s e k) :=
  ⟨p.valid _ (Height.pos_lt _ v₀),p.proper _ (Height.pos_lt _ v₀)⟩

theorem centered (r : k < s.1) (u₀ : i.val < a) (w₀ : Shear.coef (χ₀) i.val k ≠ 0) :
    (Old.pin n κ (iAt k)).val < a ∧ Shear.tip (χ₀) k = (Old.pin n κ (iAt k)).val ∧
      Old.delta n κ (iAt k) i ≠ 0 := by
  obtain ⟨y₀,h⟩ := p.access e r
  rw [value _ _ u₀ r] at w₀
  have f := h.retained y₀ p.kind u₀ w₀
  exact ⟨f,exact_seat r f h,h.gain_ne y₀ w₀⟩

theorem regular : Shear.Regular (χ₀) := by
  refine ⟨fun k v => sitting p.live k v,?_⟩
  intro k v
  have r : k < s.1 := v
  let i := axisAt n (Shear.tip (χ₀) k)
  have y : i.val = Shear.tip (χ₀) k := axisAt_eq ((sitting (κ:=κ) (w:=w) (e:=e) (H:=H) (X:=X) (b:=b) p.live k r).trans_le p.rows)
  by_contra g
  have h : Shear.coef (χ₀) i.val k ≠ 0 := y.symm ▸ g
  have t : i.val < a := y.trans_lt (sitting p.live _ r)
  obtain ⟨_,f,h₀⟩ := p.centered r t h
  exact h₀ ((Fin.ext (y.trans f) : i = _).symm ▸ (p.access e r).2.diag)

end Panel
end NR15.Spur

