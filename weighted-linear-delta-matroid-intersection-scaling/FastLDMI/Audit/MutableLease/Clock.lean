import FastLDMI.Audit.MutableLease.Array

/-! # The changed key is visited exactly once, independently of the data -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Scan.Machine.Code (visits)
variable {X B : Type} [DecidableEq X]

theorem tab_count (a : X) (l : List X) (d : l.Nodup) :
    visits (fun i => if i = a then 22 else 27) l + (if a ∈ l then 5 else 0) =
      31*l.length := by
  induction l with
  | nil => simp [visits]
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    specialize ih v
    by_cases h : i = a
    · subst i
      simp [visits,u] at ih ⊢
      omega
    · simp [visits,h,Ne.symm h]
      omega

omit [DecidableEq X] in
theorem bit_count (l : List X) :
    visits (fun _ => 28) l = 32*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [visits,ih,List.length_cons];omega

variable (K : Type) [Field K] [DecidableEq K] [Fintype X]

/-- The program's own dynamic clock, with no size estimate. -/
theorem put_time (d : Axis X) (x : Input X B) :
    (putCode K d).time x + 1 = 31*d.len := by
  have l := (micro_exact (putCode K d) x).2
  rw [table,(Evaluation.array_exact d (cell_exact K d x)).2] at l
  have h := tab_count x.2.1 d.indices d.nodup
  rw [if_pos (d.contains _)] at h
  rw [← l,Axis.len,← h]
  omega

theorem set_time (d : Axis X) (p : Finset X × X) :
    (setCode K d).time p = 4 + 32*d.len := by
  have l := (micro_exact (setCode K d) p).2
  rw [bits,(Evaluation.bitmap_exact d (flag_exact K d p)).2,bit_count] at l
  exact l.symm

end
end FastLDMI.Audit.MutableLease
