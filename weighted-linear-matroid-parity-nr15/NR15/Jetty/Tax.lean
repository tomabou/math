import NR15.Jetty.Parcel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review


open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 1450000

open Branched.Rescan.Renew

open NR15.Log NR15.Filtered
variable {G G' : Matrix (Fin n) (Fin n) F} {op : Sparse.Diagonal F}
  {A₀ B₀ : Matrix (Fin m) (Fin m) F} {H H' : Form F (Fin m → F)}
  {κ' : Replace.Packet F}
local notation "patch" => hot_output solver D
local notation "newAt" => hot_shift solver D b
local notation "P₀" => Old.replay τ (Sparse.Input.file (xp)) H
local notation "P₁" => Old.replay τ (page (yp)) H'
local notation "check" => checkpoints (Prod.fst (Sparse.Input.spans (xp)))

open NR15.Reel

local notation "sizeAt" => offsetSize (hot_shift solver D) b γ
local notation "cutsAt" => cut (Prod.fst (Data.runs D)) j



open NR15.Jetty
variable {toll : Fin n → ℕ}
local notation "freshAt" => fun (i : Fin n) => Prod.fst (Prod.snd (patch)) i.val

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f


end Focus

def tollAt (owner : Fin n → Fin n) (μ : Fin n → Prop) (i : Fin n) :=
  8 * (univ.filter fun x => μ x ∧ owner x = owner i).card

theorem Focus.taxes (f : Focus D book α J side j γ b (D.ids j) e)
    {owner : Fin n → Fin n} (h : ∀ i : Fin n, D.heads i.val = (owner i).val)
    (i : Fin m) :
    8 * D.demand j ≤ tollAt owner (μ₀) (e i) := by
  apply Nat.mul_le_mul_left
  have u := (f.area (e i)).mp (active e f.full.size i)
  rw [Data.mark,f.ready.width,member_at,h] at u
  have t (k) (hk : k ∈ D.delta j) : k < n := (Data.delta_mem.mp hk).1.trans_eq f.ready.width
  apply card_le_card_of_injOn (fun k => if g : k < n then (⟨k,g⟩ : Fin n) else 0)
  · intro k hk
    have v := t k hk
    obtain ⟨_,r,q⟩ := Data.delta_mem.mp hk
    simp only [dite_eq_left v]
    apply mem_filter.mpr
    refine ⟨mem_univ _,r,Fin.ext ?_⟩
    change D.mark j (Fin.val (⟨k,v⟩ : Fin n)) = true at q
    rw [Data.mark,f.ready.width,member_at,h] at q
    exact q.trans u.symm
  intro k hk l hl r
  simp only [dite_eq_left (t k hk),dite_eq_left (t l hl)] at r
  exact congrArg Fin.val r

namespace Focus

end Focus
end NR53.Repair.Actual.Forest.Review
