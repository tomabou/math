import NR15.Quay.Gap
import NR15.Jetty.Owner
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


theorem owner (h : l < (arr).1) (v : Disjoint (P₀ l) z.hit)
    (m : z.e i ∈ P₀ l) (t : z.e j ∈ P₀ l) : a.q.u.owner i = a.q.u.owner j := by
  have r := z.gate.run l h v
  exact a.q.trip.slot_owner z.record.2.2.1 r.right (z.clean_slot h v)
    (r.mem.mp t) (r.mem.mp m)

theorem tariff (h : l < (arr).1) (v : Disjoint (P₀ l) z.hit)
    (m : z.e i ∈ P₀ l) (t : z.e j ∈ P₀ l) : (pay₀) i = (pay₀) j := by
  unfold Review.tollAt
  rw [z.owner h v m t]

theorem land {j' o : ℕ} (r : gw ((pay₀) i) l j' o (z.e i)) :
    ∃ t, Course z.e arr end₁ l t ∧
      ∀ j, z.e j ∈ P₀ l →
        leafPrice wo where₀ (z.e j) = leafValues wn a.q.out.1 j ∧
        ∀ k, a.q.G j k = (1 : Matrix (Fin wn) (Fin wn) F) j k := by
  have v : Disjoint (P₀ o) z.hit := Set.disjoint_left.mpr (fun _ => r.clean _)
  have h := (r.order.trans r.next).trans r.good
  have g := v.mono_left (z.record.1.marked.sorted.nested (Nat.zero_le _)
    (r.order.trans r.next).le r.good r.first r.last)
  have u := z.gate.run l h g
  have y := z.drop r
  obtain ⟨⟨t,w⟩,s⟩ := z.stable _ _ _ _ y
  refine ⟨_,u.after w ⟨_,y.first⟩,?_⟩
  intro j m
  obtain ⟨b,p⟩ := s j (u.mem.mp m)
  exact ⟨(z.gate.fees l h j m (Set.disjoint_left.mp g m)).trans b,p⟩

end OriginMap
end NR15.Bay
