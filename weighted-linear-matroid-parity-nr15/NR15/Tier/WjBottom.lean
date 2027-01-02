import NR15.Tier.WjWhole
import NR15.Tier.WiPrefix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}


open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {file : Refill.File F} {vs : Fast.Ranges}
  {init : Fin n → ℤ} {form₀ : Form F (Fin n → F)}
  {o k m : ℕ} {rr : Route F n Y} {disp : Display F} {trial : Mem F}

variable [NeZero n]
local notation "r₀" => Old.replay τ file form₀
local notation "o₀" => Postorder.Split.cut (Prod.fst vs) k
local notation "l₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n file vs k
local notation "w₀" => paper file vs disp
local notation "count₀" => Prod.fst (Prod.fst vs) + Prod.fst (Prod.fst vs)

set_option maxHeartbeats 1100000
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "δ₀" => slack (Refill.File.rows file) π init
local notation "h₀" => handle file vs k
local notation "d₀" => Route.delay r₀ o₀ l₀
local notation "L₀" => Route.now r₀ o₀ l₀



open NR15.Watch
variable {q' : Fin n → ℤ} {i j : Fin n}

open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner

local notation "p₀" => packetPile τ (Refill.File.rows file)

/-- Every quiet checkpoint has the original leaf fees and depths.
After that checkpoint a pop can reach only the last slack-many units. -/
theorem Trail.bottom (t : Trail τ file vs π init form₀ vs.1.1 κ q' P G)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (e : k ≤ vs.1.1) :
    ∃ κ₁ q₁ p₁ G₁, Edge τ file π init form₀ o₀ κ₁ q₁ p₁ G₁ ∧
      ∀ i, Quiet ((r₀).owner o₀) π init i →
       q₁ i = π i ∧ (spanAt κ₁ i.val:ℤ) = (r₀).tall o₀ i ∧
       (∀ j, Recording.label τ i ≠ Recording.label τ j →
        shared file.tape i j 0 o₀ = shared κ₁ i j 0 κ₁.1) ∧
       ∀ l, l ≤ (p₀ κ₁ q₁ i).2.1 →
        (Watch.bottom (p₀ κ₁ q₁ i) l:ℤ) + δ₀ < (r₀).tall o₀ i →
        Watch.Save (p₀ κ₁ q₁ i) (p₀ κ q' i) l := by
  obtain ⟨κ₁,q₁,p₁,G₁,s,r⟩ := t.prefix f le_rfl e
  have u : o₀ ≤ file.count := by
    rcases lt_or_eq_of_le e with y|rfl
    · exact le_trans (Nat.le_add_right _ _)
        ((f.flow.length y).trans_le (f.flow.blocks.upper y))
    exact f.flow.blocks.last.le
  have z := t.edge
  rw [f.flow.blocks.last] at z r
  refine ⟨_,_,_,_,s.edge,?_⟩
  intro i x
  obtain ⟨y₁,y₂,y₃⟩ := s.edge.clean a c v u x
  refine ⟨y₁,y₂,y₃,?_⟩
  intro l w h
  apply (r i).save l w
  rw [packet_length]
  have d := z.close a c v i
  omega

end NR15.Small.Screen.Dual.Forecast.Sprint
