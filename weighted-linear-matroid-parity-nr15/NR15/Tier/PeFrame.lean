import NR15.Tier.PdTable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Finset
variable {I : Type*} {T : I → ℝ} {F : Type} [Field F] [DecidableEq F]
  {n m i j t u : ℕ} {f : Mem ℕ}

variable {A : Type} {r : Strip A}

theorem stamp_next (r : Strip A) (t : ℕ) :
    stamp (stageOf r) (t+1) = write (stageOf r) t (stamp (stageOf r) t) := rfl

theorem stamp_entry (s : i < r.1.1) (t : ℕ) :
    (stamp (stageOf r) t).1 i =
      if r.2.1 i < t then r.2.2.2.2 i else r.2.2.1 i := by
  induction t with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)];rfl
  | succ t ih =>
    rw [stamp_next]
    change replaceAt (distribute r.2.1 r.1.1 t) (stamp (stageOf r) t).1 r.2.2.2.2 i = _
    rw [update_at _ _ _ _ s,ih]
    split_ifs <;> first | rfl | omega

theorem stamp_history (s : i < r.1.1) (d : t < u) :
    (stamp (stageOf r) u).2 t i =
      if r.2.1 i = t then r.2.2.2.1 i
      else if r.2.1 i < t then r.2.2.2.2 i else r.2.2.1 i := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [stamp_next]
    change store (stamp (stageOf r) u).2 u
      (replaceAt (distribute r.2.1 r.1.1 u) (stamp (stageOf r) u).1 r.2.2.2.1) t i = _
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl | h
    · rw [store_same,update_at _ _ _ _ s,stamp_entry s]
    rw [store_other _ _ h.ne]
    exact ih h

theorem launch_read (s : i < r.1.1) (d : t < r.1.2) :
    launch r t i = if r.2.1 i = t then r.2.2.2.1 i
      else if r.2.1 i < t then r.2.2.2.2 i else r.2.2.1 i :=
  stamp_history s d

end NR53.Recovery.Mid.Fir.Fast
