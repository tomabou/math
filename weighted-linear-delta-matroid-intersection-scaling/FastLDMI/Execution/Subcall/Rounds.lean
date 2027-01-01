import FastLDMI.Execution.Subcall.Trial

/-! # Replacing each charged attempt, including the final one -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Trial
variable [DecidableEq I] [Field K] [DecidableEq K]
  {w : Session (Packet (Fin n) I K) U V X}
  {c : Marked.Controller (Fin n) I K} {α : I → ℤ} {d : Data (Fin n) I}
  {x y : Packet (Fin n) I K} {q : Cap} {t : ℕ} {l : Tape}

theorem done_iff (g : ℕ) : (success g).value = true ↔ g = 0 := by
  rw [success_value]
  simp

theorem again_iff (g : ℕ) : (success g).value = false ↔ 0 < g := by
  rw [success_value]
  simp only [decide_eq_false_iff_not]
  omega

theorem replay (a : Exact (Marked.attempt c α) w.run)
    (h : Marked.Loop c α d x q y t) :
    ∃ l, Loop w d x q y l ∧ t = elapsed l := by
  induction h with
  | stop go =>
    obtain ⟨k,e,f⟩ := (a _ _ _).mp go
    rw [← header_value] at e
    exact ⟨_,.done e ((done_iff _).mpr rfl),by rw [round_ticks,f]⟩
  | more go u tail ih =>
    obtain ⟨k,e,f⟩ := (a _ _ _).mp go
    obtain ⟨r,h,g⟩ := ih
    rw [← header_value] at e
    exact ⟨_,.more e ((again_iff _).mpr u) (change_value ..) h,
      by rw [append,append,round_ticks,retry_ticks,f,g]⟩

theorem original (a : Exact (Marked.attempt c α) w.run)
    (h : Loop w d x q y l) :
    Marked.Loop c α d x q y (elapsed l) := by
  induction h with
  | done go stop =>
    obtain rfl := (done_iff _).mp stop
    rw [round_ticks]
    rw [header_value] at go
    exact .stop ((a _ _ _).mpr ⟨_,go,rfl⟩)
  | more go u shift tail ih =>
    obtain rfl := cap_ext (shift.symm.trans (change_value ..))
    rw [append,append,round_ticks,retry_ticks]
    rw [header_value] at go
    exact .more ((a _ _ _).mpr ⟨_,go,rfl⟩) ((again_iff _).mp u) ih

theorem exact_run (d : Data (Fin n) I) (a : Exact (Marked.attempt c α) w.run) :
    Exact (Marked.batchOp c α d) (run w d) := by
  intro x y t
  constructor
  · rintro ⟨k,g,e⟩
    obtain ⟨l,h,f⟩ := replay a g
    exact ⟨_,⟨l,h,rfl⟩,by rw [append,append,begin_ticks,end_ticks,e,f]⟩
  · rintro ⟨l,⟨k,h,g⟩,e⟩
    exact ⟨_,original a h,by rw [e,g,append,append,begin_ticks,end_ticks]⟩

end Trial

end
end FastLDMI.Subcalls
