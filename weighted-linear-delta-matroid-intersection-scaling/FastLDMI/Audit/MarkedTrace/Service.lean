import FastLDMI.Audit.MarkedTrace.Handlers

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

def boot (x : Global.Cache.Raw T I K) : Run T I K (Square T I K × Cargo T I K) :=
  (prepare c x).run

def watch (α : I → ℤ) (x : Packet T I K) : Run T I K (Packet T I K) :=
  (observeAll c α x).run

def respond (α : I → ℤ) (x : Packet T I K) (p : Marked.Answer T I) :
    Run T I K (Packet T I K × ℕ) :=
  (handle c α x p).run

theorem boot_exact (x : Global.Cache.Raw T I K) :
    Exact c (boot c x) (Marked.boot c x) := (prepare c x).ok

theorem watch_exact (α : I → ℤ) (x : Packet T I K) :
    Exact c (watch c α x) (Marked.watchProgram c α x) := (observeAll c α x).ok

theorem respond_exact (α : I → ℤ) (x : Packet T I K) (p : Marked.Answer T I) :
    Exact c (respond c α x p) (Marked.respond c α x p) := (handle c α x p).ok

theorem init_iff (x : Global.Cache.Raw T I K) (y : Square T I K × Cargo T I K) (t : ℕ) :
    Marked.init c x y t ↔ y = (boot c x).value ∧ t = units c (boot c x).path := by
  rw [Marked.init,(boot_exact c x).1,(boot_exact c x).2]

theorem watch_iff (α : I → ℤ) (x y : Packet T I K) (t : ℕ) :
    Marked.watchOp c α x y t ↔ y = (watch c α x).value ∧ t = units c (watch c α x).path := by
  rw [Marked.watchOp,(watch_exact c α x).1,(watch_exact c α x).2]

end
end FastLDMI.Audit.MarkedTrace
