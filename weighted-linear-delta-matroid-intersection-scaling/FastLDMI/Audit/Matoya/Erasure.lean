import FastLDMI.Audit.Matoya.Program
import FastLDMI.Audit.Matoya.EraseLoop

/-! # The unannotated result, order of unit operations and storage are exactly Matoya's -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

variable [Field K] [DecidableEq K] {z : K → Bool} {D : Dimensions}
    {f : A → B} {p : Code (arithmetic K ℚ) f}
    {x : A} {r t : Report K B}

theorem Run.erase (e : ZeroOracle z) (a : Run D z p x r) : p.Exec x r.erase := by
  induction p with
  | atom => rw [Run] at a; rw [Code.Exec]; exact fire.erase e a
  | reciprocal => exact False.elim a
  | pair _ _ ia ib =>
    rw [Run] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    rw [Code.Exec]
    exact ⟨_,_,ia g,ib h,Report.erase_pair ..⟩
  | seq _ _ ia ib =>
    rw [Run] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    rw [Code.Exec]
    exact ⟨_,_,ia g,ib h,Report.erase_seq ..⟩
  | cond _ _ _ ic ia ib =>
    rw [Run] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    rw [Code.Exec]
    refine ⟨u.erase,v.erase,ic g,?_,Report.erase_branch ..⟩
    dsimp only [Report.erase]
    split at h
    next t => rw [if_pos t]; exact ia h
    next t => rw [if_neg t]; exact ib h
  | casesOpt _ _ _ ic ia ib | casesSum _ _ _ ic ia ib =>
    rw [Run] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    rw [Code.Exec]
    refine ⟨u.erase,v.erase,ic g,?_,Report.erase_casesTag ..⟩
    dsimp only [Report.erase]
    cases t : u.value <;> rw [t] at h
    · exact ia h
    · exact ib h
  | tab _ _ p ih =>
    rw [Run] at a
    obtain ⟨h,v,u,g,f,rfl⟩ := a
    rw [Code.Exec]
    exact ⟨v,u.erase,f.erase (step := fun i a => Run D z p (x,i) a)
      (P := fun i a => p.Exec (x,i) a) (fun _ _ r => ih r) (aligned g),
      Report.erase_tab g.erase ..⟩
  | scan _ _ _ _ q ia ib =>
    rw [Run] at a
    obtain ⟨u,h,v,g,e,f,rfl⟩ := a
    rw [Code.Exec]
    exact ⟨u.erase,v.erase,ia g,
      f.erase (body := fun y i t => Run D z q (x,y,i) t)
        (Q := fun y i t => q.Exec (x,y,i) t) (fun _ _ _ r => ib r) (aligned e),
      Report.erase_scan e.erase ..⟩

end FastLDMI.Audit.Matoya
