import NR15.Cliff.Loss
import NR15.Bluff.Kept
import NR15.Survey.Paid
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


namespace OriginMap
variable (z : OriginMap a.q)
include z

theorem census :
    Cliff.Census z.e where₀ z.hit P₁ := by
  refine ⟨Cliff.trace_of z.record.1 (sound₀ x) ?_,fun i v => z.map.color i v⟩
  intro l h
  rw [z.gate.zone l h]
  rintro _ ⟨j,_,rfl⟩
  exact ⟨j,rfl⟩

theorem limited (pf : Proof a key fare) :
    Cliff.Bound z.e arr g₁ h₂ where₀ z.hit a.q.z.hit (pay₀ ∘ a.back) (cap₁ ∘ a.back)
      cap₁ (a.log key) P₁ :=
  ⟨z.record.1,sound₀ x,z.census,z.exact_log key,z.crossing pf z.back,
    fun _ => z.real_discharged⟩

theorem debt (pf : Proof a key fare) :
    Aux.losses N₀ R₀ where₀ (a.log key) z.hit ≤
      7 * (∑ j : Fin wn, Mouth.value P₁ j.val) +
        (∑ j : Fin wn, Mouth.value P₁ j.val * pay₀ j) + 16*(fare + a.q.fee) := by
  have h := (z.limited pf).losses_le (fee:=pay₀) (fun j => by rw [Function.comp_apply,z.back])
  exact h.trans (Nat.add_le_add_left pf.billing _)

end OriginMap


end NR15.Bay
