import NR15.Flag.TorchRaw
import NR15.Flag.TorchCost
import NR15.Flag.TorchArray
/-! One row ID per possible physical event. Rows are keyed by
persistent physical names as soon as they leave the reverse sweep. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}


abbrev Bulk (F : Type) := Plan F × Mem ℕ
abbrev Target (F : Type) := Bulk F × ℕ
def code (q : ℕ) (c : Bool) := 2*q + if c then 1 else 0
def slotAt (v : Target F) := v.2/2
def colorAt (v : Target F) := decide (v.2%2 = 1)
def wantAt (v : Target F) : Want F := (v.1.1,slotAt v,colorAt v)
def selected (v : Target F) :=
  let p := v.1.1.2.2 (slotAt v)
  if colorAt v then p.2 else p.1
def extract (v : Target F × Mem F) :=
  emit (seats (selected v.1)) v.1.1.2 v.2 (fun _ => 0)
def seed (v : Target F) := extract (v,original (wantAt v))
def grid (v : Bulk F) : Grid F :=
  table (fun v => 2*size v.1) (fun _ _ => 0) seed v
def width (v : Target F) := total (wantAt v) + (seats (selected v)).1
def work (v : Bulk F) := ∑ i ∈ range (2*size v.1), (width (v,i)+1)

theorem code_slot (A : Bulk F) (n : ℕ) (c : Bool) :
    slotAt (A,code n c) = n := by cases c <;> simp [slotAt,code] <;> omega
theorem code_color (A : Bulk F) (n : ℕ) (c : Bool) :
    colorAt (A,code n c) = c := by cases c <;> simp [colorAt,code] <;> omega
theorem want_code (A : Bulk F) (n : ℕ) (c : Bool) :
    wantAt (A,code n c) = (A.1,n,c) := by rw [wantAt,code_slot,code_color]

theorem code_inj (h : code n c = code m c) : n = m := by unfold code at h;omega

namespace Certified
variable {B : Plan F} (b : Certified x s E p₀ B)
local notation "key₀" => (((B,ξ),code q.val c) : Target F)
local notation "id₀" => (fun i : Fin N => ξ i.val)

include b
theorem coding : code q.val c < 2 * size B := by
  have h := time_bound q
  have v := q.isLt
  rw [b.length]
  unfold code
  split <;> omega

theorem seats_code : Fold.Names (seats (selected key₀)) (region p₀ q c) := by
  unfold selected
  rw [code_slot,code_color]
  cases c
  · exact (b.heavy q).names
  exact (b.pale q).names

theorem grid_at (keys : Function.Injective id₀) (h : i₀ ∈ region p₀ q c) :
    grid (B,ξ) (code q.val c) (ξ i₀.val) = original (B,q.val,c) i₀.val := by
  rw [grid,table,tab_in _ _ b.coding,seed,extract,emit_on b.seats_code keys h,want_code]

theorem width_le {L : ℕ} (e : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    width key₀ ≤ size B + 2 * (#(Body p₀ q) * L) + #(Body p₀ q) := by
  rw [width,want_code,(b.seats_code).card]
  exact Nat.add_le_add (b.total_le e) (card_le_card (subset p₀ q c))

end Certified
end NR15.Flag.Aux.Torch
