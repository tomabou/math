import NR15.Shoal.Material

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}

def ground (u : Bank.Old F n) (D : Matrix (Fin n) (Fin n) F) (z : Cabinet F) : Bank.New F n :=
  ⟨z,D,Bank.Signals D u.rows⟩

namespace Material

variable (a₀ : Material τ A c L J l z x s labels solver X W u B ν G D)
include a₀

theorem good (R : ℕ) (Z : Grid F) :
    Bank.Good (destination ν s (s.changes solver)) u
      (ground u D (hot_workplace solver n z x s labels R Z).1) := by
  obtain ⟨h,_,_,_,k⟩ := a₀.output R Z
  exact ⟨⟨_,h⟩,k.sums,fun _ _ _ => rfl⟩

theorem live :
    Roots X.root u.owner (rowBits n s.rows) u.price u.pile u.matrix B := by
  have t := a₀.lower.desk.roots
  have w := a₀.lower.showAt
  have a : X.root = Recording.label τ := by
    rw [a₀.terms.root]
    funext i
    simp only [destination,Recording.label,Reprice.Task.snd,Reprice.Task.name,a₀.target.place]
  rw [w.owner,w.price,w.pile,row_bits,w.rows] at t
  rwa [a]

set_option maxHeartbeats 720000 in
theorem fit (R : ℕ) (Z : Grid F) :
    Peak.Fit X (destination ν s (s.changes solver)) G u
      (ground u D (hot_workplace solver n z x s labels R Z).1) := by
  obtain ⟨h,_,_,k,_⟩ := a₀.output R Z
  refine ⟨⟨B,_,Peak.join a₀.terms (b₁:=ground u D (hot_workplace solver n z x s labels R Z).1)
    a₀.live h ?_ a₀.refresh.newBasis⟩,k⟩
  rw [← a₀.lower.showAt.owner]
  exact a₀.update.level R _

end Material


end NR15.Shoal
