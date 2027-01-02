import NR15.Tier.GePrefix
import NR15.Tier.PcTrial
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
set_option maxHeartbeats 900000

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

open NR53.Repair.Actual.Middle.Transit
variable {ls ls' : NR15.Log.Pair F} {src : Moves F}
local notation "piece" => hot_series solver D j


namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem keep_pair (iss : Issuer F) (h : HotSolves solver)
    (a : Alike κ D.file.tape (μ₀)) (t : D.cool j = true)
    (q : BasisMove book G) (y : ∀ i, Line (patch).2.2 G i) :
    Commute (NR15.Reel.full n κ b γ.nodes) G := by
  rw [f.old_equal a t]
  obtain ⟨_,_,_,r,_⟩ := f.ready.kept
  obtain ⟨_,_,g⟩ := f.root.tape r
  exact commute_extra (full_block g) (block_lift (f.untouched iss h t y) trivial_block
    (f.global_into q)) (Commute.one_right _)

theorem buffered (iss : Issuer F) (h : HotSolves solver)
    (a : Alike κ D.file.tape (μ₀))
    (r : NR15.Reel.Bundle n κ D.runs.1 src)
    (p : Orderly n κ) (p' : Orderly n (patch).1.1) (s : Sane n (patch).1.1)
    (q : BasisMove book G) (y : ∀ i, Line (patch).2.2 G i)
    {X Y : Matrix (Fin n) (Fin n) F}
    (v : Buffered (earlier D n j) G X Y ls) :
    Buffered (earlier D n j ∪ Set.range e) G
      (X * NR15.Reel.full n κ b γ.nodes) (Y * NR15.Reel.full n (patch).1.1 (newAt) (sizeAt))
      (if D.cool j then ls else shoot src solver D j ls) := by
  have l := f.old_section a
  by_cases c : D.cool j = true
  · rw [ite_eq_left c]
    exact v.skip ((f.old_equal a c).trans (f.new_equal (solver:=solver) c).symm) (l.localizes p)
      (l.units p) (f.keep_pair iss h a c q y) f.disjoint_prefix
  rw [ite_eq_right c]
  have l' := f.new_section iss h c
  have o := (f.old_record r a p _).2 v.old
  have w := (f.new_record iss h c p' s _).2 v.new
  exact v.take o.1 w.1 o.2 w.2 (l.units p) (l'.units p')
    (l.localizes p) (l'.localizes p') f.disjoint_prefix

end Focus
end NR53.Repair.Actual.Forest.Review
