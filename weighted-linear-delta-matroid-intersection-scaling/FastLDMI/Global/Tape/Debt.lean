import FastLDMI.Global.Tape.Interval

/-! # The cost depends only on the hit tests and is unchanged by reversal -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}

variable {x : List A} {g : A → Test U} {y : List (Test U)}

theorem peak_map (L : ℕ) (g : A → Test U) (x : List A) :
    peak g L x = peak id L (x.map g) := by
  classical
  unfold peak
  apply congrArg (univ.sup ·)
  ext i
  have z : continuous id (x.map g) i ↔ continuous g x i := by
    simp [continuous]
  rw [Pressure.depth,Pressure.depth]
  simp only [z,weighted,List.map_map]
  rfl

theorem peak_opposite (L : ℕ) (x : List (Test U)) :
    peak id L x = peak id L x.reverse := by
  classical
  unfold peak
  apply congrArg (univ.sup ·)
  ext i
  have z : continuous id x.reverse i ↔ continuous id x i := by
    simp [continuous]
  rw [Pressure.depth,Pressure.depth]
  simp [z,weighted]

def debt (S : Finset ℕ) (M a : ℕ) (y : List (Test U)) :=
  (Pressure.plan id S).debt M a y

theorem debt_map (g : A → Test U) (S : Finset ℕ) (M a : ℕ) (x : List A) :
    (Pressure.plan g S).debt M a x = debt S M a (x.map g) := by
  unfold debt Schedule.debt
  apply Finset.sum_congr rfl
  intro L _
  exact congrArg (rate M a L * ·)
    (cast (valid g L) (valid id L) (peak_map L g))

theorem debt_reverse (S : Finset ℕ) (M a : ℕ) (y : List (Test U)) :
    debt S M a y.reverse = debt S M a y := by
  unfold debt Schedule.debt
  apply Finset.sum_congr rfl
  intro L _
  exact congrArg (rate M a L * ·) (opposite (valid id L) (peak_opposite L))

theorem expressed (S : Finset ℕ) (M a : ℕ) (l : Pack U K) :
    stock S M a l = debt S M a (l.map Stage.test) := debt_map .. 

theorem opposite_stock (h : l.map Stage.test = (r.map Stage.test).reverse) :
    stock S M a l = stock S M a r := by rw [expressed,expressed,h,debt_reverse]

theorem funded {d : A → ℕ} {a' b' : Wave U} (h : Follows g d a' x b')
    (r : l.map Stage.test = x.map g) :
    stock S M a l ≤ S.card*(M^3*(12*weighted d x)) := by
  rw [expressed,r,← debt_map]
  exact h.fund S M a

end
end FastLDMI.Global.Tape
