import NR15.Ledge.Stay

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
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill
namespace OriginMap
variable (z : OriginMap a.q)
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
variable {i j : Fin (wide₁ x)} {l : ℕ}
include z

local notation "fp" => groundTape x
local notation "gw" => Jetty.Gap (peeled x) (rowBits wo (rank₀ x)) (· ∈ z.hit)
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
local notation "P₁" => Old.area wn (groundTape x)
local notation "end₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))

open NR15.Ledge
variable {σ : Fin (wide₀ x) → Fin (wide₁ x)} {log : NR15.Flag.Aux.Log}
local notation "chg" => (Review.tollAt a.q.u.owner a.q.z.hit ∘ σ)
local notation "mx" => (fun r : Fin (wide₁ x) => key r.val)
local notation "use₀" => ((fun r : Fin (wide₁ x) => key r.val) ∘ σ)
local notation "ge" => Exact arr (rank₀ x) z.hit chg use₀
local notation "home" => ∀ i, σ (z.e i) = i
local notation "free" => ∀ i, log.1 (z.e i).val = i.val
local notation "final₁" => Prod.fst (Prod.snd (Return.board a))



theorem anchor (pf : Proof a key fare) (p : home) (v : ge log) (b : free) :
    ∃ B, Contract z.e where₀ a.tree (raw₀ x) B a.raw arr final₁ log z.hit σ := by
  obtain ⟨B,h,r⟩ := z.port
  have y := z.crossing pf p
  refine ⟨B,z.record.1,a.catalog,h,y.permit v,b,p,fun _ => y.goes v,
    fun _ k _ => z.same pf p v k,fun _ k _ => z.stored pf p v k,?_⟩
  intro l k i w j t
  exact (r i j (z.leg (z.reaches pf p v k w).1) (z.leg (z.reaches pf p v k t).1)).trans
    (z.entry pf p v k w t).symm

theorem corrected (pf : Proof a key fare) (p : home) (v : ge log) (b : free) : Aux.Retained where₀ a.tree log σ z.hit := by
  obtain ⟨_,h⟩ := z.anchor pf p v b
  exact h.retained

theorem axes (pf : Proof a key fare) (p : home) (v : ge log) (b : free) (o : Fin wo) (s : Aux.survives where₀ log o) :
    z.transfer (Skew.axis F o) = Skew.axis F (σ o) := by
  obtain ⟨_,h⟩ := z.anchor pf p v b
  obtain ⟨l,t,w,d⟩ := h.active s
  have q : z.e (σ o) ∈ P₀ l := d ▸ w
  obtain ⟨_,r,_,m⟩ := z.reaches pf p v t q
  have y : 2 ≤ key (σ o).val := (show 2 ≤ 3 by decide).trans r
  have u : (1 : Matrix (Fin wn) (Fin wn) F) (σ o) = Skew.axis F (σ o) := by
    funext j
    simp [Skew.axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  calc
    _ = z.transfer (Skew.axis F (z.e (σ o))) := congrArg _ (congrArg _ d)
    _ = _ := z.unit pf ((funext m).trans u)
      ((funext (fun j => (pf.shifted.localAt (σ o) y j).1)).trans u)

end OriginMap
end NR15.Bay
