import NR53.ProbeTryPaid

/-! The common width is characterized by a unique cut of a monotone sequence of tests. The time theorem obtains this number from a guarded doubling loop followed by bisection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {H : Type} [Fintype H] {D₀ : Skew.Family F (Fin n) (Ordinary.Name p S)}
  {R : Skew.Hubs D₀ H} {e : LocalAxes J S ≃ Fin m}
  {place : Ordinary.End p S → Fin n} {g : Fin n → Prop}
  {x : Front.PricedData F} {d : Mem ℕ}

variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Ordinary.Key F}

structure Threshold (z : CommonJob F) (b : ℕ) : Prop where
  pos : 0 < b
  le : b ≤ limitOf z
  test : ∀ M, tryWidth z.1 z.2 M = true ↔ M ≤ b

/-- Mathematical value fixed by the tests. The code obtaining it is constructed by
    `Doubling.paid` with a guard and a bounded loop. -/
def commonWidth (z : CommonJob F) :=
  Bisect.boundary (Doubling.bad (tryWidth z.1 z.2) (limitOf z+1)) (limitOf z+1) - 1

theorem Threshold.value {z : CommonJob F} {n : ℕ} (b : Threshold z n) :
    commonWidth z = n := Doubling.last b.test (Nat.lt_succ_of_le b.le)

def commonTree (z : CommonJob F) := (planTo z.1 (commonWidth z)).2.2.2.2

namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

theorem exact_threshold (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (lim : G.Maxima A W D J S f)
    {j} (y : j ∈ G.pick S) (l : ∀ i ∈ G.pick S, f j ≤ f i) :
    Threshold (X,key) (f j) :=
  ⟨(lim j y).pos,(lim j y).cap,fun _ => b.threshold v u h lim y l⟩

theorem commit_common (u : Ordinary.Presents A J S W D key)
    (h : Feasible A W D J S) (endpoints : ∃ f, G.Maxima A W D J S f)
    (ordinary : ¬(G.nodes S).special S.card) :
    Threshold (X,key) (commonWidth (X,key)) ∧
    Instruction G A W D J S (readTree m (commonTree (X,key))) := by
  obtain ⟨f,lim⟩ := endpoints
  obtain ⟨j,y,_,l⟩ := lim.minimum b.reduced
  have u₀ := b.exact_threshold v u h lim y l
  refine ⟨by rw [u₀.value];exact u₀,f,lim,?_⟩
  rw [ite_eq_right ordinary]
  refine ⟨j,y,l,?_⟩
  unfold commonTree
  rw [u₀.value]
  have z := b.capped v (f j)
  have s : ∀ i ∈ G.pick S, f j ≤ testBounds m t (f j) w i.val := by
    intro i q; exact z.best i q _ le_rfl (((lim i q).room.mono (l i q)).1)
  have r := z.saturated s
  rw [show readTree m (planTo X (f j)).2.2.2.2 =
      G.move D (fun i => testBounds m t (f j) w i.val) from b.motion (testBounds m t _ w),r]

end ForSet

end NR53.Forest
