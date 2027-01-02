import NR15.Shoal.Depth
import NR15.Mast.Layer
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

open NR15.Ridge NR53.Phys.Bands NR53.Branched.Rescan.Period

theorem tipAt (z : Cabinet F) (i : Fin n) (d : ℕ) :
    Ridge.tip (deck n z) d i = Level.head z i d := by
  cases d with
  | zero => rfl
  | succ d => simp [Ridge.tip,Ridge.deck,Ridge.head,Ridge.tag,Ridge.cell,
      Level.head,Level.label,Level.depth,piles]; rfl

theorem zoneAt (c : Level.Own z n) (e : Ordered n z)
    (g : i ∈ Level.cell z d j) : Ridge.zone (deck n z) d i = Level.cell z d j := by
  have a (i : Fin n) (q : d ≤ Level.depth z i.val) :
      (Ridge.tip (deck n z) d i).val = Level.label z i.val d := by
    rw [tipAt,Level.head,dite_eq_left ((Level.layers c e d).valid i q)]
  ext k
  change (d ≤ Level.depth z k.val ∧ Ridge.tip (deck n z) d k =
      Ridge.tip (deck n z) d i) ↔ d ≤ Level.depth z k.val ∧ Level.label z k.val d = j.val
  exact and_congr_right fun h => by rw [Fin.ext_iff,a _ h,a _ g.1,g.2]

theorem thick (c : Level.Own z n) (e : Ordered n z) (w : Bound.Broad n z) :
    Thick (deck n z) := by
  intro i d h
  have r := Level.layers c e d
  obtain ⟨j,t⟩ := r.covers i h.le
  rw [zoneAt c e t]
  have u := r.tree j ⟨i,t⟩
  exact w d j u.here ((Level.step u t h).1 _ u.here)

theorem broad (c : Level.Own z n) (e : Ordered n z)
    (w : Thick (deck n z)) : Bound.Broad n z := by
  intro d i a h
  rw [← zoneAt c e a]
  exact w _ _ h

end NR15.Shoal
