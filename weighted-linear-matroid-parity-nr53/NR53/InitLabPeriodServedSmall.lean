import NR53.InitLabPeriodServed

/-! An archived small subtree returns its selected original labels and pays from its local rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Wedge Wedge.Recover Recovery
open Substitute Substitute.Pool Recovery.Labels
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D H r m N t k : ℕ} {i j : Fin n} {δ : ℝ}
  {a : Recovery.Book.Argument F} {p₀ : Recovery.Book.Solver F}
  {R : Region} {W : Set ℕ} {v : Mem F}
  {L : Set (Fin n)} {π s : Fin n → ℤ}
  {A : Tagged F (Fin n) (Fin m)} {y : Labels.Name (Recovery.Book F)}
  {z : Upper.EndPoint F} {c w : ℤ}
open Recovery.Pins
variable {β : ℝ} {x : Upper.Entry F}

theorem Served.small {y₀ : Labels.Name (Recovery.Book F)} {C : ℕ}
    (e : 0 < δ) (b : SubtreeEstimate δ) (sol : Recovery.Book.HandlesTime δ p₀ C)
    (q : LocalPages y₀ W R r k A j L π s) (eq : Set.EqOn y₀.2.2 y.2.2 W)
    (d : 0 < r) (h : r+1 ≤ H) (w₀ : r+1 ≤ N) (lim : k ≤ N)
    (p : m ≤ N) (g : y.1.2 = m+n) (labels : y₀.1.2 = m)
    (ptr : y.2.1 = (false,m+n+1,t)) {o : Recovery.Page F} {z : Mem ℕ}
    (record : y.2.2 t = Gate.entry o m (y₀.1.1,z) y₀.2.1) :
    Served δ p₀ (smallFee δ H N) N D r y (extendIds A) j L π s := by
  intro v w c test
  have f : Gate.plain (y,v) ≠ true := by simp [Gate.plain,Labels.count,ptr,g]
  have u : Gate.scan (y,v) ≠ true := by simp [Gate.scan,Labels.count,ptr,g]
  have a : Gate.originalCount (y,v) = m := by
    simp [Gate.originalCount,Gate.record,ptr,record,Gate.entry]
  have g₀ : Gate.resume (y,v) = ((y₀.1,y₀.2.1,y.2.2),v) := by
    rw [Gate.resume,a]
    simp [Gate.record,ptr,record,Gate.entry,← labels]
  have called : Recovery.Book.Serves (Gate.resume (y,v)) R
      (Recovery.Book.responseTo A j v) := by
    rw [g₀]
    exact q.present _ eq v w c test
  have nn := smallFee_nn e H N
  refine RepliesAt.endpoint _ (width_paid (by omega) nn r) (congrArg Prod.fst ptr)
    ?_ ?_ (extend_response (sol _ _ _ called).1)
  · rw [Gate.answer,ite_eq_right f,ite_eq_right u,a]
  rw [Gate.permits,ite_eq_right f,ite_eq_right u,a]
  exact ⟨(Nat.cast_le.mpr p).trans (width_covered nn N r),R,_,called,
    (q.time e b d h w₀ lim).trans (le_add_of_nonneg_left (by positivity))⟩

end NR53.Branched.Rescan.Period
