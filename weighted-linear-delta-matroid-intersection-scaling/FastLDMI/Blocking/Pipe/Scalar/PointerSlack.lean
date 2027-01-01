import FastLDMI.Blocking.Pipe.Scalar.QueuedNext

/-! A hit retires an outstanding stop. A miss spends one unit of the numerical cursor. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

theorem Sound.next (h : Sound width A loc jobs p (k+1)) (e : Queued jobs p q (k+1))
    (u : 0 < width) :
    Sound width A loc jobs (retire k (failed width A loc q k) p).value k := by
  constructor
  · intro i m
    rw [retire_value]
    split
    next t =>
      obtain ⟨⟨_,j⟩,v⟩ := (failed_iff u e i).mp t
      exact lower i (j ▸ h.high i m) v
    exact h.high _ m
  intro i m
  rw [retire_value]
  split
  · exact fun v => False.elim (lt_irrefl _ v)
  next t =>
    intro v
    by_cases a : p i = k+1
    · rw [a,Nat.add_sub_cancel]
      exact by_contra fun r => t ((failed_iff u e i).mpr ⟨⟨m,a⟩,r⟩)
    exact h.settled _ m (by omega)

def left (p : CursorMap n) (k : ℕ) (i : Fin n) := p i + if p i ≤ k then 1 else 0
def potential (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :=
  ∑ i ∈ jobs, left p k i

theorem left_eq (e : Queued jobs p q (k+1)) (h : Moved jobs p k ys) (i : Fin n)
    (m : i ∈ jobs) :
    left p (k+1) i = left (retire k ys p).value k i +
      if i ∈ q (k+1) then 1 else 0 := by
  simp only [left,retire_value,e.exact _ (by omega) le_rfl i,m,true_and]
  by_cases z : i ∈ ys
  · have := (h.origin i z).2
    rw [if_pos z]
    split_ifs <;> omega
  rw [if_neg z]
  split_ifs <;> omega

theorem spent (e : Queued jobs p q (k+1)) (h : Moved jobs p k ys) :
    potential jobs p (k+1) = potential jobs (retire k ys p).value k + (q (k+1)).length := by
  have y : jobs.filter (fun i => i ∈ q (k+1)) = (q (k+1)).toFinset := by
    ext i
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun m => ⟨((e.exact _ (by omega) le_rfl i).mp m).1,m⟩⟩
  rw [potential,Finset.sum_congr rfl (left_eq e h),sum_add_distrib]
  rw [← Finset.sum_filter,y]
  simp only [Finset.sum_const_zero,Finset.sum_const,nsmul_eq_mul,mul_one,
    List.toFinset_card_of_nodup (e.simple _ (by omega) le_rfl)]
  rfl

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
