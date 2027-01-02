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


def Shots (l : ℕ) (v : NR15.Log.Pair F) := v.1.1 ≤ l ∧ v.2.1 ≤ l

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem one_shot (iss : Issuer F) (h : HotSolves solver)
    (a : Alike κ D.file.tape (μ₀))
    (r : NR15.Reel.Bundle n κ D.runs.1 src)
    (p : Orderly n κ) (p' : Orderly n (patch).1.1) (s : Sane n (patch).1.1)
    (u : j < D.size) (l : Shots c ls) :
    Shots (c + (6*D.cap)*(if D.accept j then D.cols j else 0))
      (weave src solver D j ls) := by
  unfold weave
  split
  · next v =>
      split
      · exact ⟨le_add_right l.1,le_add_right l.2⟩
      next w =>
        have av := Data.live.mpr ⟨u,v⟩
        have act := Data.active_mem.mpr ⟨av,w⟩
        obtain ⟨_,_,_,f⟩ := t.focus u v
        let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
        have b := t.used_height av
        have d := t.ready.cap act
        have z := (t.ready.local_size av).2
        have y := (f.hot_amount iss h).2
        exact ⟨(f.old_record r a p ls.1).1.trans
          (Nat.add_le_add l.1 (Nat.mul_le_mul_right _ (by omega))),
          (f.new_record iss h w p' s ls.2).1.trans
          (Nat.add_le_add l.2 (Nat.mul_le_mul_right _ (by omega)))⟩
  exact ⟨le_add_right l.1,le_add_right l.2⟩

theorem sized (iss : Issuer F) (h : HotSolves solver)
    (a : Alike κ D.file.tape (μ₀))
    (r : NR15.Reel.Bundle n κ D.runs.1 src)
    (p : Orderly n κ) (p' : Orderly n (patch).1.1) (s : Sane n (patch).1.1) :
    Shots (6*D.cap*D.width) (woven src solver D) := by
  have g : ∀ k ≤ D.size, Shots (6*D.cap*∑ i ∈ range k,
      if D.accept i then D.cols i else 0) (weaveTo src solver D k) := by
    intro k b
    induction k with
    | zero =>
      simp only [range_zero,sum_empty,mul_zero]
      exact ⟨le_rfl,le_rfl⟩
    | succ k ih =>
      rw [sum_range_succ,Nat.mul_add]
      exact t.one_shot iss h a r p p' s b (ih (Nat.le_of_succ_le b))
  have y := g D.size le_rfl
  rw [← sum_filter,← Data.used] at y
  exact ⟨y.1.trans (Nat.mul_le_mul_left _ t.widths),y.2.trans (Nat.mul_le_mul_left _ t.widths)⟩

end Prepared
end NR53.Repair.Actual.Forest.Review

