import NR15.Ledge.Cross
import NR15.Delta.Pair
import NR15.Boat.Seal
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
set_option maxHeartbeats 350000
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


theorem place (pf : Proof a key fare) (p : home) (v : ge log) (b₀ : Open wo arr log l) (w : z.e i ∈ P₀ l) : 0 < Level.depth a.tree i.val := by
  obtain ⟨t,r⟩ := (z.crossing pf p).goes v b₀
  rw [←a.catalog.height]
  exact lt_of_le_of_lt (Nat.zero_le _) (inc (r.mem.mp w) r.right)

theorem stored (pf : Proof a key fare) (p : home) (v : ge log) (b₀ : Open wo arr log l) (w : z.e i ∈ P₀ l) :
    Sources where₀ a.tree z.e i := by
  obtain ⟨g,r,t,_⟩ := z.reaches pf p v b₀ w
  exact z.base g (z.place pf p v b₀ w) (t.trans (pf.fee ((show 2 ≤ 3 by decide).trans r) (z.real g)))

theorem same (pf : Proof a key fare) (p : home) (v : ge log) (b₀ : Open wo arr log l) (w : z.e i ∈ P₀ l) :
    (z.e i).val < Level.count where₀ ↔ i.val < Level.count a.tree := by
  change (z.e i).val < rank₀ x ↔ i.val < Digit.height a.frame
  rw [a.after.2.1]
  exact z.map.color _ (Set.disjoint_left.mp (((z.crossing pf p).permit v).clear b₀) w)

theorem entry (pf : Proof a key fare) (p : home) (v : ge log) (b₀ : Open wo arr log l) (w : z.e i ∈ P₀ l) (s : z.e j ∈ P₀ l) :
    a.raw i j = readable wn (matrix x) i j := by
  obtain ⟨h,r,_,u⟩ := z.reaches pf p v b₀ w
  obtain ⟨h',r',_,u'⟩ := z.reaches pf p v b₀ s
  rw [a.finalPrice,Logbook.cut,Matrix.of_apply,if_pos ⟨a.zero (z.real h),a.zero (z.real h')⟩]
  have r₀ : 2 ≤ key i.val := (show 2 ≤ 3 by decide).trans r
  have r₁ : 2 ≤ key j.val := (show 2 ≤ 3 by decide).trans r'
  rw [Quay.fixed _ (fun k => (pf.shifted.localAt i r₀ k).1)
    (fun k => (pf.shifted.localAt j r₁ k).1),Quay.fixed _ u u']

end OriginMap
end NR15.Bay
