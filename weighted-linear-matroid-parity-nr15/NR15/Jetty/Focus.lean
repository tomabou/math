import NR15.Jetty.Parcel
import NR15.Jetty.Lift
import NR15.Jetty.Cool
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


theorem pass (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (a : ∀ i, Line (patch).2.2 G i)
    (cost : ∀ i, 8 * D.demand j ≤ toll (e i))
    (p₁ : Blank D.file.tape (Set.range e) b)
    (p₂ : Blank (patch).1.1 (Set.range e) (newAt)) :
    NR15.Jetty.Pass D.file.tape (patch).1.1 side (μ₀) toll G (D.old n) (freshAt)
      (Set.range e) b (newAt) γ.nodes (sizeAt) := by
  have y := f.plot u p₁
  have l₀ : (xp).file.count = γ.nodes := f.count
  by_cases c : D.cool j = true
  · have z := f.hot_cover (solver:=solver)
    have g := f.hot_length (solver:=solver)
    rw [f.hot_large c] at z g
    rw [g.trans f.copied.2]
    have t := y.within
    change NR15.Jetty.Within D.file.tape (Set.range e) b (xp).file.count at t
    rw [l₀] at t
    refine coolPass (z.copy f.copied.1) f.fits t p₁ p₂ ?_ ?_
    · intro i m
      have p := f.hot_idle iss h c i (by rwa [f.full.size])
      exact p.2.1.trans p.1.symm
    exact fun i m => f.untouched iss h c a i (by rwa [f.full.size])
  obtain ⟨_,τ,G₀,l,y₁,y₂,t,H,H',b₀⟩ := f.resolution u h s w d₀ q
  have z := f.plotted iss h c y₂ p₂
  obtain ⟨p,r⟩ := f.hot_stored iss h c
  rw [← l₀,r]
  refine activePass (D:=G₀) (low:=(xp).file.price m 0) (high:=(page (yp)).price m 0)
    y z (fun i => (f.order.fee _ i).symm) p.prices
    (fun i => f.global_rows iss h c t a (e i) (active e f.full.size i)) cost ?_
  obtain ⟨_,v⟩ := f.tinted (by rw [s];exact d₀)
  intro k j' o i g
  rw [f.bit_local] at g
  exact landed b₀ y₁ y₂ v g (by simp)

end Focus
end NR53.Repair.Actual.Forest.Review
