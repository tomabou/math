import NR15.Islet.Info
import NR15.SweepScan.Pass
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
namespace WithCut
variable (s : WithCut z f d)
include s


theorem step (h : ℕ) :
    Copy z.1.1 f (Front.write z (info z)) (Front.write (sub z f h d) (info (sub z f h d))) := by
  rw [s.list]
  refine ⟨s.toWorking.step,fun _ p => s.cell h p,?_,?_,?_⟩
  · intro j p q
    change book (sub z f h d) j = _
    rw [book,post,store_other _ _ (show j ≠ point (sub z f h d) from s.toWorking.sep p q)]
    exact s.copy.dormant _ p q
  · intro j p
    have y : (sub z f h d).1.1.2.1 (point (sub z f h d)) = z.1.1.2.1 (point z) := names_same s.here h
    have t : point (sub z f h d) = point z := rfl
    have w : (sub z f h d).1.1.1 = z.1.1.1 := rfl
    have e : size (sub z f h d) = size z := rfl
    change pointers (sub z f h d) (info z) j = pointers z (info z) j
    rw [pointers,pointers,y,t,w,s.hit,e]
    split
    · have v : (sub z f h d).1.2.2.1 j = z.1.2.2.1 j := s.copy.pointers _ p
      simp only [paint_apply,moveLink,s.join h p,t,v]
    split
    · simp only [store,show (sub z f h d).1.2.2.1 j = z.1.2.2.1 j from s.copy.pointers _ p]
    exact s.copy.pointers _ p
  intro j p
  have e : size (sub z f h d) = size z := rfl
  simp only [Front.write,paint_apply,e,s.shade h p,
    show (sub z f h d).1.2.2.2 j = z.1.2.2.2 j from s.copy.groups _ p]

end WithCut

theorem Copy.advance (g : Closed x f) (c : Copy x f a d) (t : k < count x) (h : ℕ) :
    Copy x f (visit (jobs x k a)) (visit (jobs (cut x f h) k d)) := by
  have p := Nat.mod_lt k (show 0 < x.1.1 from Nat.pos_of_ne_zero
    fun e => by simp [count,e] at t)
  have e : active (jobs (cut x f h) k d) = active (jobs x k a) := c.eligible g p h
  change Copy x f (if active (jobs x k a) then _ else a)
    (if active (jobs (cut x f h) k d) then _ else d)
  rw [e]
  split
  next u =>
    have w : WithCut (jobs x k a) f d := ⟨⟨g,c.ready,c.ready.active g p u⟩,c⟩
    exact w.step h
  exact c

theorem Closed.trace (g : Closed x f) (h : ℕ) (t : k ≤ count x) :
    Copy x f (course x k) (Rake.sequence (guard x f h) (cut x f h) k) := by
  induction k with
  | zero => exact g.seed h
  | succ k ih => exact (ih (by omega)).advance g (Nat.lt_of_succ_le t) h


end NR15.Islet
