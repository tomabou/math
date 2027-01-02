import NR15.Root.MdPatch
import NR15.Root.MdFirst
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

/-- Pair of rows whose first common archive cell is an active small cell. -/
def Shared (κ : Replace.Packet F) (pick : ℕ → Prop) (i j : Fin n) :=
  ∃ t < κ.1, pick t ∧ i ∈ Old.area n κ t ∧ j ∈ Old.area n κ t

structure Meeting (κ : Replace.Packet F) (pick : ℕ → Prop) (i j : Fin n) (t : ℕ) : Prop where
  bound : t < κ.1
  chosen : pick t
  left : i ∈ Old.area n κ t
  right : j ∈ Old.area n κ t
  first : ∀ s, s < t → pick s → i ∈ Old.area n κ s → j ∉ Old.area n κ s

theorem Meeting.shared (a : Meeting κ pick i j t) : Shared κ pick i j :=
  ⟨t,a.bound,a.chosen,a.left,a.right⟩

theorem Shared.meets (a : Shared κ pick i j) : ∃ t, Meeting κ pick i j t := by
  let P := fun t => t < κ.1 ∧ pick t ∧ i ∈ zone t ∧ j ∈ zone t
  have x : ∃ t, P t := a
  obtain ⟨b,c,g,y⟩ := Nat.find_spec x
  exact ⟨_,b,c,g,y,fun s w r v u => w.not_ge
    (Nat.find_min' x ⟨w.trans b,r,v,u⟩)⟩

def outer (κ : Replace.Packet F) (m : Mem Bool) (p : ℕ) :=
  scan 0 (fun t u => if m t && places κ t p then t else u)

def crown (κ : Replace.Packet F) (m : Mem Bool) (L : Layers) (k : ℕ) :=
  outer κ m (Spur.point κ (Hull.stop L k)) κ.1

def red (κ : Replace.Packet F) (b : Mem Bool) (t i : ℕ) := b i && places κ t i

def side (n : ℕ) (κ : Replace.Packet F) (b : Mem Bool) (t : ℕ) :=
  (enumerate (red κ b t) n,enumerate (places κ t) n)

def field (n : ℕ) (κ : Replace.Packet F) (b m : Mem Bool) (L : Layers) (k : ℕ) :=
  side n κ b (crown κ m L k)

theorem later (f : Mem Bool) (k : ℕ) (u : k < l) (v : f k = true) :
    let g := scan 0 (fun t x => if f t then t else x) l
    k ≤ g ∧ g < l ∧ f g = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [scan]
    split
    next w => exact ⟨Nat.le_of_lt_succ u,Nat.lt_succ_self _,w⟩
    next w =>
      have t := ih (lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun y => w (y ▸ v)))
      exact ⟨t.1,t.2.1.trans (Nat.lt_succ_self _),t.2.2⟩

structure Envelope (κ : Replace.Packet F) (pick : ℕ → Prop) (k t : ℕ)
    (n : ℕ) [NeZero n] : Prop where
  bound : t < κ.1
  chosen : pick t
  above : Old.area n κ k ⊆ Old.area n κ t
  contains : ∀ i j, Shared κ pick i j →
    i ∈ Old.area n κ k ∨ j ∈ Old.area n κ k → i ∈ Old.area n κ t ∧ j ∈ Old.area n κ t

theorem Partition.envelope (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
    (u : ∀ t < κ.1, m t = true ↔ pick t) (w : k < L.1) :
    Envelope κ pick (hi₀ k) (crown κ m L k) n := by
  have e := z₀.bound h w
  let p := tip (hi₀ k)
  let f := fun t => m t && places κ t p.val
  have y : p ∈ zone (hi₀ k) := (h.proper e).pivot
  have r : f (hi₀ k) = true := (Bool.and_eq_true ..).mpr ⟨(u _ e).mpr (z₀.last w).2.2,y⟩
  unfold crown
  rw [h.axis e]
  let c := outer κ m p.val κ.1
  obtain ⟨a,b,g⟩ := later f _ e r
  change hi₀ k ≤ c at a
  change c < κ.1 at b
  obtain ⟨x,t⟩ := (Bool.and_eq_true ..).mp g
  have y₁ : p ∈ zone c := t
  have z : zone (hi₀ k) ⊆ zone c := h.nested a b y y₁
  refine ⟨b,(u _ b).mp x,z,?_⟩
  rintro i j ⟨o,e₀,a₀,i₀,j₀⟩ g₀
  have y₂ : zone o ⊆ zone c := by
    rcases le_total o (hi₀ k) with l|l
    · rcases g₀ with g|g
      · exact (h.nested l e i₀ g).trans z
      exact (h.nested l e j₀ g).trans z
    have t : p ∈ zone o := by
      rcases g₀ with g|g
      · exact h.nested l e₀ g i₀ y
      exact h.nested l e₀ g j₀ y
    have r : f o = true := (Bool.and_eq_true ..).mpr ⟨(u _ e₀).mpr a₀,t⟩
    exact h.nested (show o ≤ c from (later f _ e₀ r).1) b t y₁
  exact ⟨y₂ i₀,y₂ j₀⟩

abbrev Piecewise (F : Type) := (Replace.Packet F × Mem ℕ) × Layers × ℕ

def pointAt (q : Piecewise F) := Spur.point q.1.1 (Hull.stop q.2.1 q.2.2)
def valueAt (q : Piecewise F) (n i : ℕ) :=
  if decide (i = pointAt q) then (0:F)
  else Hull.read n q.1.1 q.2.1 q.1.2 q.2.2 i
def earlier (q : Piecewise F) (n i j : ℕ) :=
  if places q.1.1 (Hull.address n q.2.1 q.1.2 q.2.2 i) j then 0 else valueAt q n i
def together (q : Piecewise F) (i j : ℕ) :=
  places q.1.1 (Hull.stop q.2.1 q.2.2) i && places q.1.1 (Hull.stop q.2.1 q.2.2) j

def writeCell (U : Frame F) (q : Piecewise F) (n i j : ℕ) : Stamp F :=
  let x := U.1 i j
  let p := pointAt q
  let changed := x - valueAt q n i * U.1 p j - valueAt q n j * U.1 i p
  let preview := x - earlier q n i j * U.1 p j - earlier q n j i * U.1 i p
  (changed,if U.2.2 i j then U.2.1 i j else preview, U.2.2 i j || together q i j)

def window (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers) (k : ℕ) : Piecewise F :=
  ((κ,p₀),L,k)

def proceed (n : ℕ) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (b m : Mem Bool) (k : ℕ) (U : Frame F) :=
  let s := field n κ b m L k
  patch U s.1 s.2 (writeCell U (window κ p₀ L k) n)

def mixed (U : Frame F) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (k : ℕ) (b m : Mem Bool) (i j : Fin n) :=
  if b i.val && places κ (crown κ m L k) i.val && places κ (crown κ m L k) j.val then
    writeCell U (window κ p₀ L k) n i.val j.val
  else peek U i.val j.val

theorem proceeded (U : Frame F) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (k : ℕ) (b m : Mem Bool) (i j : Fin n) :
    peek (proceed n κ p₀ L b m k U) i.val j.val = mixed U κ p₀ L k b m i j := by
  exact painted U _ (g:=red κ b (crown κ m L k)) (h:=places κ (crown κ m L k)) i.isLt j.isLt

namespace Partition
variable (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
include z₀ h
local notation "ω" => window κ p₀ L k

theorem point_eq (w : k < L.1) : pointAt (ω) = (tip (hi₀ k)).val :=
  h.axis (z₀.bound h w)

theorem coeff (w : k < L.1) (i : Fin n) : valueAt (ω) n i.val = u₂ k i := by
  by_cases e : i = tip (hi₀ k)
  · subst i
    have q := (z₀.proper h w).diag
    rw [pivot w] at q
    rw [valueAt,z₀.point_eq h w,decide_eq_true rfl,ite_eq_left rfl,q]
  have r := z₀.source_eq h w i e
  have p : i.val ≠ (tip (hi₀ k)).val := fun a => e (Fin.ext a)
  rw [valueAt,z₀.point_eq h w,r]
  simp [Hull.read,Hull.address,window,h.axis (z₀.bound h w),p]
  exact if_congr (and_congr decide_eq_true_iff decide_eq_true_iff) rfl rfl

theorem forecast (w : k < L.1) (i j : Fin n) :
    earlier (ω) n i.val j.val = earlyRow κ L p₀ k i j := by
  rw [earlier,earlyRow,z₀.coeff h w]
  exact if_congr Iff.rfl rfl rfl

end Partition

end NR15.Root.Slice
