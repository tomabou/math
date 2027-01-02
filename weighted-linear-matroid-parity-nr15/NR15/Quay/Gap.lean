import NR15.Quay.Port
import NR15.Quay.Name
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

theorem gate : Shore.Gate z.e arr fp z.hit (leafPrice wo where₀) (leafValues wn (matrix x)) :=
  z.record.2.1

theorem dark (d : z.e i ∉ z.hit) :
    (rowBits wo (rank₀ x) (z.e i) = true ↔ rowBits wn (rank₁ x) i = true) := by
  simp only [rowBits,decide_eq_true_eq]
  exact z.map.color _ d

theorem clean_slot (h : l < (arr).1) (v : Disjoint (P₀ l) z.hit) :
    Pine.Calm a.q.z.hit (P₁ l) := by
  intro i r t
  exact Set.disjoint_left.mp v (((z.gate.run _ h v).mem).mpr r) (z.real_discharged t)

theorem drop {j' o : ℕ} (r : gw ((pay₀) i) l j' o (z.e i)) :
    Jetty.Gap fp (rowBits wn (rank₁ x)) a.q.z.hit ((pay₀) i) l j' o i := by
  have v : Disjoint (P₀ o) z.hit := Set.disjoint_left.mpr (fun _ => r.clean _)
  have w := z.gate.run o r.good v
  have b := z.record.1.marked
  have d := r.next.trans r.good
  have m := z.gate.run j' d
    (v.mono_left (b.sorted.nested (Nat.zero_le _) r.next.le r.good r.mid r.last))
  have u := z.gate.run l (r.order.trans d)
    (v.mono_left (b.sorted.nested (Nat.zero_le _) (r.order.trans r.next).le r.good r.first r.last))
  refine ⟨r.order,r.next,w.right,u.mem.mp r.first,m.mem.mp r.mid,w.mem.mp r.last,
    z.clean_slot r.good v,?_,?_⟩
  · rw [← u.count _ (u.mem.mp r.first),← m.count _ (m.mem.mp r.mid)]
    exact r.long
  obtain ⟨x',e,h,t⟩ := r.dark
  rw [w.zone] at e
  obtain ⟨y,h',rfl⟩ := e
  exact ⟨_,h',(z.dark (r.clean _ (w.mem.mpr h'))).mp h,mt m.mem.mpr t⟩

end OriginMap
end NR15.Bay
