import FastLDMI.Audit.Matoya.Program
import FastLDMI.Audit.Matoya.Fill
import FastLDMI.Audit.Matoya.Integers
import FastLDMI.Audit.Field.Integral

/-! # Obtaining an execution with scalar operands, in the original order -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

variable [Field K] [DecidableEq K] {z : K → Bool} {D : Dimensions}
    {f : A → B} {p : Code (arithmetic K ℚ) f}
    {x : A} {r t : Report K B}

open ReductionAudit FieldCheck

theorem restore {L : ℕ} {u : Execution B} (e : ZeroOracle z)
    (c : simple p.control = true) (d : bounded D p) (a : Annotated L p x u) :
    ∃ r, Run D z p x r ∧ r.erase = u ∧ r.Fits L := by
  induction p with
  | atom =>
    rw [Annotated] at a
    obtain ⟨r,h,i,j⟩ := recover e a.1 a.2
    exact ⟨_,h,i,j⟩
  | reciprocal => contradiction
  | pair _ _ ia ib | seq _ _ ia ib =>
    rw [Annotated] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    obtain ⟨l,r⟩ := d
    rw [Code.control,simple,Bool.and_eq_true] at c
    obtain ⟨y,m,rfl,q⟩ := ia c.1 l g
    obtain ⟨w,n,rfl,t⟩ := ib c.2 r h
    first
      | exact ⟨.pair y w,⟨y,w,m,n,rfl⟩,Report.erase_pair ..,q.pair t⟩
      | exact ⟨.seq y w,⟨y,w,m,n,rfl⟩,Report.erase_seq ..,q.seq t⟩
  | cond _ _ _ ic ia ib | casesOpt _ _ _ ic ia ib | casesSum _ _ _ ic ia ib =>
    rw [Annotated] at a
    obtain ⟨u,v,g,h,rfl⟩ := a
    obtain ⟨t,l,r⟩ := d
    rw [Code.control,simple,Bool.and_eq_true,Bool.and_eq_true] at c
    obtain ⟨y,m,rfl,q⟩ := ic c.1.1 t g
    dsimp only [Report.erase] at h
    cases w : y.value <;> rw [w] at h
    all_goals
      first
        | obtain ⟨b,u,rfl,j⟩ := ia c.1.2 l h
        | obtain ⟨b,u,rfl,j⟩ := ib c.2 r h
      first
        | refine ⟨.branch y b,⟨y,b,m,?_,rfl⟩,Report.erase_branch ..,q.branch j⟩
        | refine ⟨.casesTag y b,⟨y,b,m,?_,rfl⟩,Report.erase_casesTag ..,q.casesTag j⟩
      rw [w]; exact u
  | tab _ k p ih =>
    rw [Annotated] at a
    obtain ⟨v,t,u,rfl⟩ := a
    obtain ⟨l,r⟩ := d
    obtain ⟨h,g⟩ := HeaderStep.make K l
    obtain ⟨y,m,rfl,q⟩ := materialize (step := fun i a => Run D z p (x,i) a)
      (P := fun i a => Annotated L p (x,i) a) (L := L) (fun _ _ a => ih c r a) g u
    exact ⟨.tab h v y,⟨h,v,y,g,m,rfl⟩,Report.erase_tab g.erase ..,(g.fits L).tab q _⟩
  | scan _ k s _ p ia ib =>
    rw [Annotated] at a
    obtain ⟨u,v,f,xs,rfl⟩ := a
    obtain ⟨d₀,l,r⟩ := d
    obtain ⟨h,g⟩ := HeaderStep.make K d₀
    rw [Code.control,simple,Bool.and_eq_true] at c
    obtain ⟨y,m,rfl,q⟩ := ia c.1 l f
    obtain ⟨w,n,rfl,t⟩ := fold (body := fun y i t => Run D z p (x,y,i) t)
      (Q := fun y i t => Annotated L p (x,y,i) t) (L := L) (fun _ _ _ a => ib c.2 r a)
      xs (aligned g)
    exact ⟨.scan h s y w,⟨y,h,w,m,g,n,rfl⟩,Report.erase_scan g.erase ..,(g.fits L).scan q t _⟩

end FastLDMI.Audit.Matoya
