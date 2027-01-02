import NR15.Cliff.Apply
import NR15.Cliff.Toll
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 550000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}

local notation "N₀" => Root.High.wide (t₁ x)
local notation "R₀" => Root.High.high (t₁ x)
local notation "h₁" => NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x))
local notation "P₁" => scale₁ x
local notation "cap₁" => (fun i : Fin wn => key i.val)
local notation "g₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))
local notation "h₂" => Prod.fst (Prod.snd (Return.board a))


theorem sum_prices (x : Attempt F c) :
    (∑ j : Fin (wide₁ x), Mouth.value (scale₁ x) j.val) ≤
      3 * Root.High.wide (t₁ x) * Root.High.high (t₁ x) := by
  have r : rank₁ x ≤ Root.High.high (t₁ x) := by
    have e : rank₁ x ≤ 2*(t₁ x).rows := (saved x).rows
    unfold Root.High.high; omega
  have b : wide₁ x ≤ Root.High.wide (t₁ x) := by
    have e : wide₁ x ≤ 2*((t₁ x).pairs+(t₁ x).rows) := (saved x).span
    unfold Root.High.wide; omega
  refine (Cliff.entire (p:=scale₁ x)).trans ?_
  change Root.High.wide (t₁ x) * rank₁ x + 2*Root.High.high (t₁ x)*wide₁ x ≤ _
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ r) (Nat.mul_le_mul_left _ b)).trans (by
    apply le_of_eq;ring)

theorem owner_room (x : Attempt F c) :
    Root.High.wide (t₁ x)*block x + 2*Root.High.high (t₁ x)*reach₁ x ≤
      70*Root.High.wide (t₁ x)*NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x)) := by
  have u := Root.High.radius_le (t₁ x) (j:=turn₁ x) x.room
  have v := Pier.threshold_pos (t₁ x) (turn₁ x)
  have y := (Pier.reach_bound (t₁ x) (turn₁ x)).trans
    (Nat.mul_le_mul_left _ (show Root.High.threshold (t₁ x) (turn₁ x)+2 ≤
      3*NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x)) from by omega))
  rw [mul_assoc 2]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 y) _)
  unfold block Glide.batch
  apply le_of_eq;ring

theorem Return.tax (a : Return δ k x) :
    (∑ j : Fin wn, Mouth.value P₁ j.val * Review.tollAt a.q.u.owner a.q.z.hit j) ≤
      1120*N₀*h₁*x.count := by
  have h : #a.q.z.hit.toFinset = 2*x.count := by
    change #(Shoal.hits (layout a.q.z.τ) (axis x) (alloc x)).toFinset = _
    rw [Regrade.count,Run.switches]
    rfl
  have b := Cliff.toll (n:=wn) (p:=P₁) (S:=a.q.z.hit) (W:=reach₁ x) (H:=block x)
    (owner:=a.q.u.owner) a.q.trip.floor.lower.bound
  rw [h] at b
  exact (b.trans (Nat.mul_le_mul_left _ (owner_room x))).trans (by apply le_of_eq;ring)

theorem OriginMap.loss (z : OriginMap a.q) (pf : Proof a key fare) :
    Aux.losses N₀ R₀ where₀ (a.log key) z.hit ≤
      21*N₀*R₀ + 1120*N₀*h₁*x.count + 16*(fare + a.q.fee) := by
  have h := Nat.mul_le_mul_left 7 (sum_prices x)
  rw [←mul_assoc,←mul_assoc] at h
  exact (z.debt pf).trans (Nat.add_le_add_right (Nat.add_le_add h a.tax) _)


end NR15.Bay
