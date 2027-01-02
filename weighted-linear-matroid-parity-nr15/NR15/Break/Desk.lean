import NR15.Break.Roster
import NR15.Break.Proof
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

open NR15.Break
variable {K : Grid F}


def ceiling (a : Return δ k x) (fare : ℕ) :=
  (21*N₀*R₀ + 1120*N₀*h₁*x.count + 16*(fare + a.q.fee)) * (Root.High.stretch (t₁ x))^2

namespace OriginMap
variable (z : OriginMap a.q)
include z

theorem follows (pf : Proof a key fare) :
    Break.Follows z.startFace a.endFace (a.log key) (send x a.cargo) z.lawful
      x.count (Root.High.size (t₁ x)) (ceiling a fare) := by
  refine ⟨a.back,z.transfer,flips x,live x,changes x,z.preserved pf,?_,z.identity pf,?_,?_,?_⟩
  · intro i b
    refine ⟨i,rfl,?_⟩
    change a.back (z.old.leg (i,b)) = (layout a.q.z.τ).leg (i,b)
    rw [← z.map.leg,z.back]
  · intro Y π g h
    refine ⟨?_,⟨Y,g,h⟩⟩
    have b := z.table pf g h
    rw [←a.after.2.1] at b
    exact b
  · exact congrArg Finset.card x.correct.spent
  · change Aux.losses (N₀*(Root.High.stretch (t₁ x))^2)
      (R₀*(Root.High.stretch (t₁ x))^2) where₀ (a.log key) z.hit ≤ _
    rw [Cliff.rescale]
    exact Nat.mul_le_mul_right _ (z.loss pf)

theorem certificate (K : Grid F) (pf : Proof a key fare) :
    ∃ w : Change x.v.d (a.output K).d, Break.Certificate w
      (a.log key) (send x a.cargo) z.lawful x.count
      (Root.High.size (t₁ x)) (ceiling a fare) := by
  apply Break.certify
  rw [z.desk,a.desk]
  exact z.follows pf
end OriginMap


end NR15.Bay
