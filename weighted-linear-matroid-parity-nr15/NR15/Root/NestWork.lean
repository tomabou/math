import NR15.Root.NestRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Nest
open NR53 NR15.Run Finset NR15.Root.Index

variable {F X Y : Type} [Field F] [DecidableEq F]

variable {P : Processor F X Y} {x w z u : X} {y : Y} {n m d : ℕ} {s : Mem X}

theorem Work.trace (g : Work P x y n) (d : ℕ) (s : Mem X) :
    ∃ w t i j k, Job.Path P.machine P.test (x,d,s) (w,d,t) i k ∧
      (∀ l < d, t l = s l) ∧ P.done w = true ∧ P.answer.Runs w y j ∧ i+j ≤ n := by
  induction g generalizing d s with
  | halt h b => exact ⟨_,_,_,_,_,.nil _,fun _ _ => rfl,h,b,by simp⟩
  | next h r e _ ih =>
    obtain ⟨w,t,i,j,k,p,q,a,b,c⟩ := ih d s
    exact ⟨_,_,_,_,_,(advance_ok h r e d s).append p,q,a,b,by omega⟩
  | @node x x' z f y y' m n p t h r e _ u _ ih₁ ih₂ =>
    obtain ⟨w,s',i,j,k,P₁,Q₁,a,b,c⟩ := ih₁ (d+1) (store s d f)
    obtain ⟨v,s'',i',j',k',P₂,Q₂,a',b',c'⟩ := ih₂ d s'
    have q := pop_ok a b u (Q₁ d (by omega) |>.trans (by simp [store]))
    refine ⟨_,_,_,_,_,(((push_ok h r e d s).append P₁).append q).append P₂,?_,a',b',by omega⟩
    intro l o
    rw [Q₂ l o,Q₁ l (by omega)]
    simp [store,o.ne]
  | inc _ e ih =>
    obtain ⟨w,t,i,j,k,p,q,a,b,c⟩ := ih d s
    exact ⟨_,_,_,_,_,p,q,a,b,c.trans e⟩

theorem Work.run (g : Work P x y n) (limit : n ≤ m) : P.execute.Runs (x,m) y (n+1) := by
  obtain ⟨w,t,i,j,k,p,_,a,b,c⟩ := g.trace 0 (fun _ => x)
  have v := path_steps p
  exact ⟨_,⟨rfl,Nat.succ_pos _⟩,(w,0,t),
    ⟨by simp [Processor.test,a],_,_,p,by change k ≤ m; omega,by omega⟩,
    w,⟨rfl,Nat.succ_pos _⟩,P.answer.mono b (by omega)⟩

end NR15.Root.Nest
