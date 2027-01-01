import FastLDMI.Execution.ScalarBound.Invariant
import FastLDMI.Execution.ScalarBound.Weights
import FastLDMI.Global.Concrete.NoPacking

/-! # Uniform operand bound for every iteration of size discovery -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {c : Fin m → Int}

theorem sizes (hn : 0 < n) :
    Secure (P:=P) (limit n W) (.loop countingCode (.localOp advanceCountCode))
      (counter n 0) := by
  refine Secure.loop (fun a => ∃ k ≤ bits n, a = counter n k) ?_ ?_ ?_ ⟨0,Nat.zero_le _,rfl⟩
  · rintro _ ⟨k,h,rfl⟩
    exact size_test hn h
  · rintro _ ⟨k,h,rfl⟩ _
    exact Secure.code (size_step hn h)
  rintro _ _ _ ⟨k,_,rfl⟩ g ⟨rfl,_⟩
  exact ⟨k+1,(counting_true hn k).mp g,counter_step n k⟩

theorem prepare_range (x : X) (hn : 0 < n)
    (h : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Secure (limit n W) (prepScript P) (x,n,c) := by
  unfold prepScript
  refine Secure.seq (Secure.save (Secure.local_seq (start_size _) (sizes hn))) ?_
  rintro _ _ ⟨a,_,⟨_,_,_,⟨rfl,_⟩,e,_⟩,rfl,_⟩
  obtain ⟨_,f,_⟩ := count_run hn (k:=0) (f:=bits n) (by omega)
  have d : Task.Deterministic countLoop := by
    apply Task.Deterministic.loop
    exact local_det advanceCountCode
  obtain ⟨g,_⟩ := d e f
  subst a
  exact Secure.code (preparation x hn h)

end FastLDMI.Scaling.ScalarBound

