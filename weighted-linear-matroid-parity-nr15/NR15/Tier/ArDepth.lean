import NR15.Tier.ArJoined
import NR15.Tier.GePrefix
import NR15.Tier.SrOrder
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


open NR15.Hull
open NR15
local notation "strip₀" => hot_series solver D
local notation "prefix₀" => Splice.form n (hot_series solver D)

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem area_of_run (iss : Issuer F) (h : HotSolves solver)
    (w : k < (strip₀ j).2.1.1)
    (u : x ∈ Old.area n (strip₀ j).1 (Runs.tip (strip₀ j).2.1 k)) :
    x ∈ γ.zone := by
  have c := (f.ready.hot_item iss h f.slots.left).blocks.room w
  have v := f.hot_cover (solver:=solver)
  have a := f.hot_length (solver:=solver)
  exact f.ready.hot_new_part iss h f.root (c.trans_eq a.symm) _ (by
    change ((patch).1.1.2.1.2 _).2.2.2.2 x.val = true
    rw [v.flags _ c];exact u)

theorem affected (iss : Issuer F) (h : HotSolves solver)
    (w : k < (strip₀ j).2.1.1)
    (u : Hull.hit (strip₀ j) (μ₀) x k) :
    x ∈ Set.range e ∧ D.cool j ≠ true := by
  obtain ⟨⟨i,b,l⟩,a⟩ := u
  exact ⟨f.full.size ▸ f.area_of_run iss h w a,
    fun y => l (f.cold y i (f.area_of_run iss h w b))⟩

theorem expense (iss : Issuer F) (h : HotSolves solver) (x : Fin n) :
    Hull.depth (strip₀ j) (μ₀) x ≤ 6*D.cap ∧
    (x ∉ Set.range e → Hull.depth (strip₀ j) (μ₀) x = 0) := by
  refine ⟨?_,fun z => Hull.depth_zero (fun k w r => z (f.affected iss h w r).1)⟩
  by_cases a : D.cool j = true
  · rw [Hull.depth_zero (fun k w r => (f.affected iss h w r).2 a)]
    exact Nat.zero_le _
  have b := Data.live.mpr ⟨f.slots.left,f.accepted⟩
  have u := Data.active_mem.mpr ⟨b,a⟩
  exact (Hull.depth_le ..).trans (((f.hot_amount iss h).2).trans
    (Nat.mul_le_mul_left _ (f.ready.ready.cap u)))

end Focus

namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem depth_prefix (iss : Issuer F) (h : HotSolves solver)
    (x : Fin n) (v : k ≤ D.size) :
    Hull.depth (prefix₀ k) (μ₀) x ≤ 6*D.cap ∧
      (x ∉ earlier D n k → Hull.depth (prefix₀ k) (μ₀) x = 0) := by
  induction k with
  | zero =>
    have r : Hull.depth (prefix₀ 0) (μ₀) x = 0 := Hull.depth_empty n _ x
    exact ⟨r.trans_le (Nat.zero_le _),fun _ => r⟩
  | succ k ih =>
    have b : k < D.size := v
    have p := ih (Nat.le_of_succ_le v)
    have q : x ∉ earlier D n (k+1) → x ∉ earlier D n k := by
      rintro a ⟨j,u,r⟩
      exact a ⟨j,Nat.lt_succ_of_lt u,r⟩
    have s : Splice.Sound n (prefix₀ k) :=
      Splice.sound (fun i a => t.hot_item iss h (a.trans b))
    have r : Hull.depth (prefix₀ (k+1)) (μ₀) x = Hull.depth (prefix₀ k) (μ₀) x +
        Hull.depth (strip₀ k) (μ₀) x :=
      Hull.depth_join s (t.hot_item iss h b) _ _
    rw [r]
    by_cases a : D.accept k = true
    · obtain ⟨_,_,_,f⟩ := t.focus b a
      let : NeZero (D.ids k).1.1 := ⟨f.nonempty.ne'⟩
      have y := f.expense iss h x
      by_cases g : x ∈ earlier D n k
      · rw [y.2 (fun d => Set.disjoint_left.mp f.disjoint_prefix g d),Nat.add_zero]
        exact ⟨p.1,fun l => p.2 (q l)⟩
      rw [p.2 g,Nat.zero_add]
      exact ⟨y.1,fun l => y.2 (fun d => l ⟨k,Nat.lt_succ_self _,a,(f.order.domain _).mp d⟩)⟩
    have w : Hull.depth (strip₀ k) (μ₀) x = 0 := by
      rw [hot_series,Review.hot_item,ite_eq_right a,t.width]
      exact Hull.depth_empty n _ x
    rw [w,Nat.add_zero]
    exact ⟨p.1,fun l => p.2 (q l)⟩

theorem depth_bound (iss : Issuer F) (h : HotSolves solver) :
    Hull.HeightBound (patch).1.1 (patch).1.2.1 (μ₀) (6*D.cap) := by
  rw [t.hot_strip]
  exact Hull.heightBound (fun x => (t.depth_prefix iss h x le_rfl).1)

end Prepared
end NR53.Repair.Actual.Forest.Review

