import NR53.SelectMotion

/-! Read the common mask and the edge clock from the unmodified numerical tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {m p M : ℕ} {a : Mem ℤ} {t : TreeData} {w : Mem Bool}
  {S : Selection m} {G : Locations m t.1 (Forest.count t+1)}
  {f : Fin (Forest.count t+1) → ℕ} {J : Selection p} {A : Mat F m p}

def mask (d : ℕ) (y : Plan) : Mem Bool :=
  tab false d (fun j => y.2.2.1 (y.2.1.2.1 j))

def idle (d : ℕ) (pick : Mem Bool) : Mem ℕ :=
  tab 0 d (fun i => if pick i then 0 else 1)

def permitted (y : Plan) :=
  leastTime y.1.1 y.2.1.1 (fun k => if y.2.2.1 k then y.2.2.2.1 k else y.1.1)

def origin (x : Request) (i : ℕ) := (planTo x i).2.2.2.2

def decides (x : Request) := mask x.1.1 (plan x)
def clock (x : Request) := permitted (plan x)

theorem idle_val (pick : Mem Bool) (i : Fin m) :
    idle m pick i.val = if pick i.val then 0 else 1 :=
  tab_in _ _ i.isLt

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v

theorem selected (i : Fin m) :
    decides (request m p a t w) i.val = true ↔ G.site i ∈ G.pick S := by
  change mask m _ i.val = true ↔ _
  rw [mask,tab_in _ _ i.isLt]
  change (rules (graph m t) m t.1 w).2 (owner m t i.val) = true ↔ _
  rw [← b.seat i,b.pick_eq v]

theorem clock_iff :
    M ≤ clock (request m p a t w) ↔
      M ≤ upper m p a t ∧ ∀ k ∈ G.pick S, ∀ i ∈ G.star k, M ≤ (readTree m t).len i := by
  rw [clock,permitted,least_iff]
  change M ≤ upper m p a t ∧
    (∀ k < Forest.count t+1,
      M ≤ if (rules (graph m t) m t.1 w).2 k then
        testBounds m t (upper m p a t) w k else upper m p a t) ↔ _
  refine and_congr_right fun h => ⟨?_,?_⟩
  · intro q k u
    have z := q k.val k.isLt
    rw [ite_eq_left ((b.pick_eq v k).mpr u)] at z
    exact ((b.test_le v _ k M).mp z).2.2
  · intro q k hk
    split
    next z =>
      have y := (b.pick_eq v ⟨k,hk⟩).mp z
      exact (b.test_le v _ ⟨k,hk⟩ M).mpr ⟨h,fun n => absurd y n,q _ y⟩
    exact h
end Motor
end Bound

end NR53.Branched.Rescan.Period
