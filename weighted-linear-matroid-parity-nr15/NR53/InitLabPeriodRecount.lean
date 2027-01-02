import NR53.InitLabPeriodLift
import NR53.InitLabPeriodRange

/-! The upper lengths are identical after rerooting. Every affected axis has a single bottom card and the same cumulative upper lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}

theorem reroot_height (i b d : ℕ) (h : Pile F) :
    (reroot i b d h).2.1 = d+1 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [reroot_succ]
    exact congrArg Nat.succ (ih (Pile.pop h))

theorem reroot_sums (i b d : ℕ) (h : Pile F) :
    Pile.Sums i (reroot i b d h) := by
  induction d generalizing h with
  | zero => exact virtual_sums _ _ _
  | succ d ih =>
    rw [reroot_succ]
    exact (ih (Pile.pop h)).add _ _ _ _

theorem reroot_depth (i b : ℕ) (q : TrueDepth h) (a : d < h.2.1) :
    TrueDepth (reroot i b d h) := by
  induction d generalizing h with
  | zero => exact virtual_depth _ _ (Nat.pos_of_ne_zero (mt q.head.mp a.ne'))
  | succ d ih =>
    rw [reroot_succ]
    have z : 0 < h.2.1 := by omega
    have v := ih (q.below.pop z) (show d < h.2.1-1 by omega)
    exact v.add (Nat.pos_of_ne_zero (mt q.head.mp z.ne')) _ _ _ _

theorem reroot_path (i b : ℕ) (h : Pile F) (a : k ≤ d+1) :
    pathLength (reroot i b d h) k = pathLength h k := by
  induction d generalizing h k with
  | zero =>
    interval_cases k
    · rfl
    rw [path_pop,path_pop];rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reroot_succ,path_add,path_pop h,ih (Pile.pop h) (by omega)]
      rw [reroot_height]
      omega

theorem reroot_time (i b : ℕ) (v : TrueDepth h) (d₀ : cutDepth D h = d) (a : d < h.2.1) :
    WithinTime D 0 1 (reroot i b d h) := by
  obtain ⟨_,l,u⟩ := cut_spec v D
  rw [d₀] at l u
  refine ⟨by rw [reroot_height];omega,?_,?_⟩
  · rw [above,reroot_height,Nat.add_sub_cancel,reroot_path _ _ _ (Nat.le_succ _)]
    exact l
  intro _
  rw [through,reroot_height,Nat.add_sub_cancel,reroot_path _ _ _ le_rfl]
  exact u a

end NR53.Branched.Rescan.Period
