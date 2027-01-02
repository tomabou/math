import NR15.Break.Face
import NR15.Cliff.Amount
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


namespace Return
variable (a : Return δ k x)

def endFace : Face F :=
  ⟨t₁ x,a.frame,wn,layout a.q.z.τ,a.raw⟩

theorem named : Names (layout a.q.z.τ) a.frame.1.2.2.1.2.2 :=
  by
    change Names (layout a.q.z.τ) a.pack.2.1
    unfold pack Feed.repaired
    rw [refolded_eq]
    exact Locates.names a.first a.ready.align (fun _ => rfl)

theorem desk (K : Grid F) : Break.data (a.output K).d = a.endFace :=
  Break.face _ (a.output K).stage (a.output K).frame a.after.1 a.named
end Return

namespace OriginMap
variable (z : OriginMap a.q)
include z

def startFace : Face F :=
  ⟨t₁ x,s₁ x,wo,z.old,raw₀ x⟩

theorem desk : Break.data x.v.d = z.startFace :=
  Break.face _ x.v.stage x.v.frame rfl z.id

def lawful (π : Aux.Table F) :=
  ∃ Y, Aux.Stored (raw₀ x) (rank₀ x) Y π ∧ Aux.Supported π Y z.held
end OriginMap

theorem changes (x : Attempt F c) :
    Tight (t₁ x).array.matrix (markedCost (t₁ x).charge (cash x).marks)
      (cash x).dual (cash x).chosen (cash x).live
      ((cash x).chosen ∆ flips x) (live x) := by
  have h : (cash x).chosen ∆ flips x = occupied x := symmDiff_symmDiff_cancel_left ..
  erw [h]
  exact (x.v.marked.permitted x.correct).changes


end NR15.Bay
