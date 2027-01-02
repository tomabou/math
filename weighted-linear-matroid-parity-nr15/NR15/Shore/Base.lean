import NR15.Shore.Root
import NR15.Domino.Table
import NR15.Jetty.Ground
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

instance old_nonzero (x : Attempt F c) : NeZero (wide₀ x) :=
  Crest.width_pos (t:=t₁ x) x.v.marked.stored

abbrev peeled (x : Attempt F c) :=
  (removed (wide₀ x) (board₀ x) (initialArchive (warehouse (s₁ x)))).2
abbrev parcel (x : Attempt F c) := rejoin (along (Bay.entry x))
abbrev groundTape (x : Attempt F c) := (parcel x).1.tape

namespace OriginMap
variable (z : OriginMap a.q)
include z

theorem record :
    Catalog (wide₀ x) (tree₀ x) (peeled x) ∧
    Shore.Record z.e (peeled x) z.hit (leafPrice (wide₀ x) (tree₀ x)) a.q.z.hit (parcel x) := by
  have r := x.v.marked
  have t := (r.permitted x.correct)
  have h := Shore.commit (n:=wide₀ x) (m:=wide₁ x) (a:=z.old) (a₁:=layout a.q.z.τ)
    (e:=z.e) t.initial.full t.initial.ordered x.valid.clean x.valid.canonical x.valid.distinct
    rfl (Renew.masks (t₁ x) (reply x)) t.changes rfl z.id a.q.z.e.job.holds.names
    a.q.z.e.job.proper z.map.label r.sums
  obtain ⟨p,v⟩ := h
  refine ⟨p,?_⟩
  have e : a.q.z.hit = Cone.touch (layout a.q.z.τ) (flips x) := by
    unfold Case.hit Shoal.hits flips cash
    rw [← r.marks]
    rfl
  rw [e]
  exact v

theorem stable :
    Shoal.Stable (groundTape x) a.q.out.2.1 (rank₁ x) a.q.u.owner a.q.z.hit a.q.G
      (leafValues (wide₁ x) (matrix x)) (leafValues (wide₁ x) a.q.out.1) := by
  obtain ⟨_,_,f,s⟩ := z.record
  exact a.q.trip.ground_stable f s a.q.z.index (printer F) (hot_solves F)
end OriginMap


end NR15.Bay
