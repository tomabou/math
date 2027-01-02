import NR15.Flag.LaneSingle
import NR15.Flag.LaneDelta

/-! One complete application to a rectangular set of surviving
targets. The two permutations refer to the same target identities.
The accumulation order is independent of the retirement history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


abbrev Input (F : Type) := Tray F × Ids × Mem ℕ

def ordered (x : Input F) (L : ℕ) : Tray F :=
  (x.1.1,(0,L,cap x.1),x.1.2.2)
def priced (x : Input F) (k : ℕ) : Tray F :=
  ((x.2.1,x.1.1.2),(k,1,cap x.1),x.1.2.2)

def orderSum (x : Input F) (m i j : ℕ) :=
  ∑ l ∈ range m, result (ordered x (2^l)) i j
def priceSum (x : Input F) (i j : ℕ) :=
  ∑ k ∈ range 4, result (priced x (k+2)) (x.2.2 i) j
def cell (x : Input F) (m i j : ℕ) :=
  orderSum x (m+1) i j + priceSum x i j + result (priced x 1) (x.2.2 i) j
def run (x : Input F) (m : ℕ) :=
  grid (0:F) (rows x.1) (cols x.1) (cell x m)
def delta (x : Input F) (m i j t : ℕ) :=
  Lane.delta (stage x.1 t).1 m t (arm x.1 t i) (values x.1 t j) (pivots x.1 t j)

structure Same (x : Input F) : Prop where
  equal : x.2.1.1 = rows x.1
  inside : ∀ i < rows x.1, x.2.2 i < x.2.1.1
  align : ∀ i < rows x.1, x.2.1.2 (x.2.2 i) = x.1.1.1.2 i

structure Valid (x : Input F) (n c p : ℕ) : Prop extends Same x where
  ord : ∀ L, 0 < L → Permit (ordered x L) n c p
  fee : ∀ k, k ≠ 0 → Permit (priced x k) n c p

namespace Valid
variable {x : Input F} (u : Valid x n c p)
    (a : i < rows x.1) (b : j < cols x.1)
include u a b

theorem price (k : ℕ) (d : k ≠ 0) :
    result (priced x k) (x.2.2 i) j =
      ∑ t ∈ range (len x.1), slice (stage x.1 t).1 k 1 t (arm x.1 t i)
        (values x.1 t j) (pivots x.1 t j) := by
  rw [(u.fee k d).correct (u.inside i a) b]
  refine sum_congr rfl ?_
  intro t _
  have f : arm (priced x k) t (x.2.2 i) = arm x.1 t i :=
    congrArg (stage x.1 t).2.1 (u.align i a)
  rw [increase,f]; rfl

theorem order (L : ℕ) (d : 0 < L) :
    result (ordered x L) i j =
      ∑ t ∈ range (len x.1), slice (stage x.1 t).1 0 L t (arm x.1 t i)
        (values x.1 t j) (pivots x.1 t j) :=
  (u.ord L d).correct a b

theorem correct (m : ℕ) :
    run x m i j = ∑ t ∈ range (len x.1), delta x m i j t := by
  rw [run,grid,tab_in _ _ a,tab_in _ _ b,cell,orderSum,priceSum,u.price a b _ one_ne_zero]
  simp only [delta,Lane.delta,collect,sum_add_distrib]
  congr 1
  apply congrArg₂ (· + ·)
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => u.order a b _ (by positivity)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => u.price a b _ (by omega)

end Valid
end NR15.Flag.Replay
