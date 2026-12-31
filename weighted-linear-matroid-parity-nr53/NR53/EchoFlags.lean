import NR53.EchoCharge
import NR53.EchoPredict
import NR53.StackPop

/-! When no branch expires the general restore loop is identical to retaining the sent packet and projecting the piles. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front.EchoCheck
open Finset Matrix Skew Skew.Hubs Wedge Stages
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
variable {m : Mid F} {w : Motion} {l : Reply F} {q : Mem ℕ}

def closed (m : Mid F) :=
  decide (bucket (fun _ => 0) (fun i => (m.2 i).1) m.1.1.1.1.1.1 0 = 0)

omit [Field F] [DecidableEq F] in
theorem closed_iff (m : Mid F) :
    closed m = true ↔ ∀ i < m.1.1.1.1.1.1, (m.2 i).1 ≠ true := by
  rw [closed,decide_eq_true_eq,← not_ne_iff,bucket_iff]
  simp

def flat (m : Mid F) : Cabinet F :=
  (m.1,tab (blankPile F) m.1.1.1.1.1.1 (fun i => (m.2 i).2))

omit [DecidableEq F] in
theorem no_flip (m : Mid F) (h : closed m = true) (j i)
    (p : j < m.1.1.1.1.1.2) (r : i < m.1.1.1.1.1.1) (d : m.1.1.1.1.1.2 ≤ m.1.1.1.1.1.1) :
    undoAt m.1.1.1.1 m.2 j i = m.1.1.1.1.2.2.1 j i := by
  have a := (closed_iff _).mp h _ (p.trans_le d)
  have b := (closed_iff _).mp h _ r
  simp [undoAt,fromInside,scaleBack,a,b,edge,p]

theorem tab_ext {Y : Type} {f g : Mem Y} {y : Y} {n : ℕ}
    (a : ∀ i < n, f i = g i) : tab y n f = tab y n g := by
  funext i
  by_cases b : i < n
  · rw [tab_in _ _ b,tab_in _ _ b,a i b]
  simp [tab,b]

theorem same_restore (m : Mid F) (h : closed m = true)
    (d : m.1.1.1.1.1.2 ≤ m.1.1.1.1.1.1)
    (b : stamped m.1.1.1.1.1.2 m.1.1.1.1.1.1 m.1.1.1.1.2.2.1)
    (c : stamped m.1.2.1 m.1.1.1.1.1.1 m.1.2.2)
    (e : tab 0 m.1.1.1.1.1.1 m.1.1.1.1.2.1 = m.1.1.1.1.2.1)
    (f : tab 0 m.1.1.1.1.1.1 m.1.1.1.1.2.2.2 = m.1.1.1.1.2.2.2) :
    restoreAll m = flat m := by
  have a := (closed_iff m).mp h
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl
    (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl) rfl) (Prod.ext rfl ?_)) ?_
  · refine (tab_ext ?_).trans e
    intro i u; exact ite_eq_right (a i u)
  · exact (rect_eq (fun j v i u => no_flip m h j i v u d)).trans b
  · refine (tab_ext ?_).trans f
    intro i u; simp [undoRow,scaleBack,a i u]
  · refine (rect_eq ?_).trans c
    intro _ _ i u; simp [undoRow,scaleBack,a i u]
  · exact tab_ext (fun i u => ite_eq_right (a i u))

theorem nested {Y : Type} (y : Y) (n : ℕ) (f : Mem Y) :
    tab y n (tab y n f) = tab y n f := by
  funext i; by_cases p : i < n <;> simp [tab,p]

theorem no_open (a : x.1.1.1.1.1.2 ≤ x.1.1.1.1.1.1) (h : closed (climb x) = true) :
    hopBack x = flat (climb x) :=
  same_restore _ h a (stamp _ _ _) (stamp _ _ _) (nested _ _ _) (nested _ _ _)

end NR53.Front.EchoCheck
