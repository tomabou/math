import NR15.Bay.Frame
import NR15.Tier.UeSolver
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
variable {x : Attempt F c}

open NR53.Repair.Actual.Forest NR53.Phys.Uncut
def printer (F : Type) [Field F] [DecidableEq F] : Issuer F := Classical.choice (issuer F)
structure Run (x : Attempt F c) where
  z : Case x
  y : Slope.Panel F
  u : Bank.Old F (wide₁ x)
  book : Mem Chain.Strip
  k : ℕ
  len : ℕ
  B : Lin₁ x
  ν : Task x
  G : Mat₁ x
  D : Mat₁ x
  trip : Regrade.Trip z.τ (t₁ x).array.matrix (t₁ x).charge (cash x).dual (reply x)
      (poi x) (rank₁ x) (axis x) (alloc x) (labels x) (field x) (matrix x) z.K z.M
      (scale₁ x) (limit x) (reach₁ x) (block x) (mask x) (hot F) y u book k len B ν G D

namespace Run
variable (q : Run x)
abbrev floor := Shoal.floor (rank₁ x) q.y
abbrev group := Middle.batch (wide₁ x) (rank₁ x) (t₁ x).pairs (block x)
  (poi x) (axis x) (alloc x) q.floor (matrix x)
abbrev out := q.group.changes (hot F)
abbrev goal := destination q.ν q.group q.out
abbrev entry := Descent.initial q.z.source q.z.K
end Run
open NR53.Repair.Actual.Forest

theorem active (x : Attempt F c) : Nonempty (Run x) := by
  obtain ⟨z⟩ := hasCase x
  obtain ⟨y,u,b,k,l,B,ν,G,D,h⟩ := Regrade.trip z.frame (advance x).1
    (Pier.dimensions (t₁ x) x.v.j (ground x) x.room (wide₁ x))
    z.label (printer F) (hot_solves F)
  exact ⟨⟨z,y,u,b,k,l,B,ν,G,D,h⟩⟩

namespace Run
variable (q : Run x)

theorem shape :
    Ascent.Shape q.z.source q.goal (wide (t₁ x)) (gate (t₁ x) (turn₁ x)) 16 := by
  have h : Mouth.FitsRows (rowBits (wide₁ x) (rank₁ x)) (rank₁ x) := by
    refine ⟨q.z.e.job.bound,?_⟩
    intro i j e₁ e₂
    simpa only [rowBits,e₂,decide_true,true_eq_decide_iff] using e₁
  exact ⟨Pier.stage (t:=t₁ x) (turn₁ x) (saved x) h,(mul_assoc ..).symm.le⟩

theorem lists : Mouth.Lists q.y.2.2 (wide₁ x) (limit x) q.u.rows :=
  fun i _ j _ => q.trip.shown.shown.full i j

theorem switches (x : Attempt F c) :
    NR53.Substitute.Pool.chosen (t₁ x).pairs (axis x) ∆
    NR53.Substitute.Pool.chosen (t₁ x).pairs (alloc x) = Crest.changed (t₁ x) x.o := by
  have h := x.correct.spent
  rw [← x.v.marked.marks] at h
  exact h

theorem whole_length : q.len ≤ 2*x.count*limit x := by
  have a := q.trip.span
  rw [switches] at a
  exact a
end Run

end NR15.Bay
