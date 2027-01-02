import NR53.InitLabPeriodVirtual
import NR53.InitLabPeriodShift

/-! Recreate each saved frame above a chosen cut in reverse order, rebuilding the three prefix fields by a single push at each level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}

def restoreLevel (i : ℕ) (h : Pile F) (d : ℕ) (g : Pile F) :=
  let a := h.2.2 (h.2.1-(d+1))
  Pile.add g (lengthAt h d) a.2.1 a.2.2.1 a.2.2.2.1 i

def reroot (i b d : ℕ) (h : Pile F) :=
  scan (virtualPile F i b (lengthAt h d)) (fun k => restoreLevel i h (d-(k+1))) d

theorem restore_pop (i : ℕ) (h : Pile F) (d : ℕ) :
    restoreLevel i (Pile.pop h) d = restoreLevel i h (d+1) := by
  funext g
  simp only [restoreLevel,level_pop]
  simp only [Pile.pop,Nat.sub_sub,Nat.add_comm 1 (d+1)]

theorem reroot_zero (i b : ℕ) (h : Pile F) :
    reroot i b 0 h = virtualPile F i b h.1 := rfl

theorem reroot_succ (i b d : ℕ) (h : Pile F) :
    reroot i b (d+1) h =
      Pile.add (reroot i b d (Pile.pop h)) h.1 (Pile.top h).2.1
        (Pile.top h).2.2.1 (Pile.top h).2.2.2 i := by
  have main (k : ℕ) (a : k ≤ d) :
      scan (virtualPile F i b (lengthAt h (d+1)))
          (fun t => restoreLevel i h (d+1-(t+1))) k =
      scan (virtualPile F i b (lengthAt (Pile.pop h) d))
          (fun t => restoreLevel i (Pile.pop h) (d-(t+1))) k := by
    induction k with
    | zero => rw [level_pop];rfl
    | succ k ih =>
      rw [scan,scan,ih (by omega),restore_pop,
        show d+1-(k+1) = d-(k+1)+1 by omega]
  unfold reroot
  rw [scan,main d le_rfl,Nat.sub_self]
  rfl

theorem reroot_len (i b d : ℕ) (h : Pile F) :
    (reroot i b d h).1 = h.1 := by
  cases d with
  | zero => rfl
  | succ d => rw [reroot_succ];rfl

theorem reroot_top (i b d : ℕ) (h : Pile F) :
    Pile.top (reroot i b (d+1) h) = Pile.top h := by
  rw [reroot_succ,Pile.top_add,reroot_len]
  rfl

theorem reroot_prev (i b d : ℕ) (h : Pile F) :
    Pile.Same (reroot i b d (Pile.pop h)) (Pile.pop (reroot i b (d+1) h)) := by
  rw [reroot_succ]
  exact Pile.previous ..

end NR53.Branched.Rescan.Period
