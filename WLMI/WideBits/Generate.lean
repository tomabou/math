import WLMI.WideBits.Next

/-! # All successful and failed iterations in certificate generation -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
variable {k r n b : ℕ} {x : V} {a c d : Twin.Tree}
variable {D F : Tab ℚ r n}
abbrev record (r n : ℕ) : Link (Cert.Trace ℚ r n) (Cert.Trace ℚ r n) :=
  Twin.pair (current r n) (Twin.pair (current r n) (Twin.opt (costs r)))
abbrev data (r n : ℕ) := Twin.pair (record r n) (costs r)
abbrev stepIn (r n : ℕ) := Twin.pair (weight n) (record r n)

theorem step (z : Cert.StepIn ℚ r n) (hz : Solver.Record D F z.2)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Cert.stepCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((stepIn r n).repr z) := by
  apply either
  · apply pipe ((augIn r n).repr (z.1,z.2.1))
    · rfl
    · simplifyOut
      rfl
    · exact further (z.1,z.2.1) hz.1 hd hf
  · intro y _
    exact free rfl
  · intro y _
    exact free rfl

theorem cycle (z : Cert.StepIn ℚ r n) :
    (out (tree (Cert.stepCode (K:=ℚ) (r:=r) (n:=n)).program) ((stepIn r n).repr z)).out =
      (Cert.step z.1 z.2).map (record r n).repr (data r n).repr := by
  have he := TraceCheck.repr (p:=Cert.stepCode (K:=ℚ) (r:=r) (n:=n))
    (Twin.Proofs.WLMI.Cert.stepCode (base (@Eq ℚ))) z
  exact (congrArg Value.out he).trans (asSum _)

theorem generate (p : Input ℚ r n) (hd : Table rational (Matrix.of p.1) b)
    (hf : Table rational (Matrix.of p.2.1) b) :
    OK (budget rational r b) (tree (Cert.generateCode (K:=ℚ) (r:=r) (n:=n)).program)
      ((inputLink ℚ r n).repr p) := by
  apply opt
  · apply via (record r n).repr (data r n).repr (Cert.step p.2.2)
      (Solver.Record p.1 p.2.1) (fun u => (stepIn r n).repr (p.2.2,u))
      (Cert.init p.1 p.2.1 p.2.2) (Solver.Record.init _ _ _)
    · intro u v hu he
      have h := hu.step p.2.2
      rw [he] at h
      exact h
    · apply fork; exact TraceCheck.start; apply fork; exact TraceCheck.start; rfl
    · have he := TraceCheck.repr (p:=Build.startCode (K:=ℚ) (r:=r) (n:=n))
        (Twin.Proofs.WLMI.Model.Build.startCode (base (@Eq ℚ))) p
      simp only [Build.limit,Build.pair,tree,out_pair]
      exact congrArg₂ Value.prod he (congrArg₂ Value.prod he rfl)
    · rfl
    · intro u
      simplifyOut
      rfl
    · intro u hu
      exact step (p.2.2,u) hu hd hf
    · intro u
      exact cycle (p.2.2,u)
  · apply free
    apply fork
    · apply fork; exact TraceCheck.start; apply fork; exact TraceCheck.start; rfl
    · apply cat
      · apply cat
        · apply fork; exact TraceCheck.start; apply fork; exact TraceCheck.start; rfl
        · rfl
      · rfl
  · intro y _
    exact free rfl

end WLMI.WideBits
