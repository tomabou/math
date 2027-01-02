import NR15.Shoal.Lower
import NR15.Shoal.Cost
import NR15.Shoal.Plain
import NR15.Shoal.Measure
import NR15.Shoal.Toll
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

structure Material (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (l : Ordinary.Answer) (z : Cabinet F) (x : Tableau F) (s : Raise.Batch F)
    (labels : Mem ℕ) (solver : Sparse.Input F → Sparse.Stage F) (X : Meter.Source F n)
    (W : ℕ) (u : Bank.Old F n) (B : (Fin n → F) →ₗ[F] (Fin n → F))
    (ν : Reprice.Task (Ordinary.Name p S) n) (G D : Matrix (Fin n) (Fin n) F) : Prop where
  lower : Cut τ A c L J l z x s X.scale W u B
  duty : Duty n z x s (s.changes solver)
  smooth : Raise.Smooth s
  target : Targeted τ A c L J l s (s.changes solver) ν
  refresh : Refreshed τ ν z u.matrix B s (s.changes solver) G D labels
  lines : ∀ i, Line (Review.hot_output solver s.run).2.2 G i
  inside : Internal u.owner D
  update : MarkedUpdate τ ν z u.matrix s (s.changes solver) G D labels
  terms : Peak.Common X (destination ν s (s.changes solver)) G
  output : ∀ R Z, let y := hot_workplace solver n z x s labels R Z
    Corrected (destination ν s (s.changes solver)) u.owner u.price u.pile u.matrix D y ∧
    Rows (Transit.axisRow n Z) R D y.1 ∧
    NR15.Radius.Window u.price (evalAt n y.1.1.1.1.2) D (8 * (s.run.changed.card:ℤ)) ∧
    (∀ i j, D⁻¹ i j ≠ 0 → evalAt n y.1.1.1.1.2 j ≤ u.price i + Peak.credit X u i) ∧
    Measured n 0 y.1


end NR15.Shoal
