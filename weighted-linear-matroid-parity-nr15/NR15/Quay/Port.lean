import NR15.Quay.Entry
import NR15.Quay.Lock
import NR15.Quay.Pass
import NR15.Wade.Complete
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


theorem port :
    ∃ B : Matrix (Fin wo) (Fin wo) F,
      Wade.Passage z.e (tree₀ x) a.tree (raw₀ x) B a.raw z.hit ∧
      ∀ i j, z.e i ∈ Set.range z.old.leg → z.e j ∈ Set.range z.old.leg →
        B (z.e i) (z.e j) = readable wn (matrix x) i j := by
  have g := x.v.marked
  have u := g.permitted x.correct
  obtain ⟨a',B,e,g',p⟩ := Contact.ports u.initial.full (Mast.original u x.valid.clean)
    (Renew.masks (t₁ x) (reply x)) u.changes
  cases Contact.namesUnique z.id g'
  have j := (g.truth x.correct).toCut
  have f := g.stored.full
  have d := g.unique
  rw [g.marks] at f d
  exact ⟨B,⟨(Return.previous x).archive,a.current.archive,Quay.lock f g.sums
    (Return.previous x) g.feasible d (j.feasible g.feasible) (j.noNeutral g.feasible)
    j.tie z.id p.pivot⟩,fun i j => Quay.entry p rfl z.map.label i j⟩

theorem real_discharged 
    (u : i ∈ a.q.z.hit) : z.e i ∈ z.hit := by
  obtain ⟨j,t,r,b⟩ := (layout a.q.z.τ).real.mp u
  have q : j ∈ flips x := by
    unfold flips cash
    rw [← x.v.marked.marks]
    exact t
  apply List.mem_append_left
  exact z.old.real.mpr ⟨j,q,r,(congrArg z.e b).trans (z.map.leg _)⟩

end OriginMap
end NR15.Bay
