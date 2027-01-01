import FastLDMI.Audit.Matoya.Program
import FastLDMI.Audit.Matoya.Unique

/-! # Uniqueness of the entire native report, before erasing its operands -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

variable [Field K] [DecidableEq K] {z : K → Bool} {D : Dimensions}
    {f : A → B} {p : Code (arithmetic K ℚ) f}
    {x : A} {r t : Report K B}

theorem Run.unique (a : Run D z p x r) (b : Run D z p x t) : r = t := by
  induction p with
  | atom => rw [Run] at a b; exact fire.unique a b
  | reciprocal => exact False.elim a
  | pair _ _ ia ib | seq _ _ ia ib =>
    rw [Run] at a b
    obtain ⟨u,v,g,h,rfl⟩ := a
    obtain ⟨u',v',g',h',rfl⟩ := b
    cases ia g g'
    cases ib h h'
    rfl
  | cond _ _ _ ic ia ib | casesOpt _ _ _ ic ia ib | casesSum _ _ _ ic ia ib =>
    rw [Run] at a b
    obtain ⟨u,v,g,h,rfl⟩ := a
    obtain ⟨u',v',g',h',rfl⟩ := b
    cases ic g g'
    have eq : v = v' := by
      cases e : u.value <;> rw [e] at h h' <;> first | exact ia h h' | exact ib h h'
    rw [eq]
  | tab _ _ p ih =>
    rw [Run] at a b
    obtain ⟨h,v,u,e,f,rfl⟩ := a
    obtain ⟨h',v',u',e',f',rfl⟩ := b
    cases e.unique e'
    obtain ⟨rfl,rfl⟩ := f.unique (step := fun i a => Run D z p (x,i) a)
      (fun _ _ _ a b => ih a b) f'
    rfl
  | scan _ _ _ _ q ia ib =>
    rw [Run] at a b
    obtain ⟨u,h,v,g,e,f,rfl⟩ := a
    obtain ⟨u',h',v',g',e',f',rfl⟩ := b
    cases ia g g'
    cases e.unique e'
    rw [f.unique (body := fun y i t => Run D z q (x,y,i) t) (fun _ _ _ _ a b => ib a b) f']

end FastLDMI.Audit.Matoya
