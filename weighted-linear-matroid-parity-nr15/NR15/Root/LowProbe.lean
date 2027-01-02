import NR15.Root.Solve

/-! Sparse comparison probe. Sentinel 0 means that the component
contains no marked axis. No field scan is performed for a sentinel,
a forbidden index, or a color conflict. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Sparse
open NR53 NR15.Run Finset Engine
variable {F : Type} [Field F] [DecidableEq F]

abbrev Data (F : Type) := (Table F × Mem ℕ) × Mem Bool × Mem Bool
abbrev Call (F : Type) := Engine.Query (Data F)

def skip (z : Call F) := decide (z.2.1 = 0) || decide (z.2.2 = 0)
def eligible (z : Call F) :=
  z.1.2.1 (z.2.1-1) && z.1.2.1 (z.2.2-1) &&
    decide (z.1.2.2 (z.2.1-1) = z.1.2.2 (z.2.2-1))

def raw (z : Call F) : Low F := (z.1.1,z.2.1-1,z.2.2-1)

def bypass (g : Report) : Engine.Probe (Data F) :=
  fun z y t => y = (z.1,g) ∧ 1 ≤ t

def scan : Engine.Probe (Data F) :=
  fun z y t => y.1 = z.1 ∧ y.2.1 = true ∧ Scan (Low.pack (raw z)) y.2.2 t

def probe : Engine.Probe (Data F) :=
  Fork skip (bypass blank) (Fork eligible scan (bypass (false,Stack.zero)))

theorem pay_scan : Bill F (scan (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have d : Budget T := fun i => (h i).2.2.2.1
  have t := ((show Fixed F (raw (F:=F)) by circuit).paid a d).seq
    (pay_low.paid (b:=fun i => (b i).2.2) fun i => (h i).2.2)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  exact (p.fst.pair (((Fixed.bit true).paid a d).pair t)).congr fun i =>
    Prod.ext (h i).1.symm (Prod.ext (h i).2.1.symm rfl)

theorem pay_bypass (b : Bool) : Bill F (bypass (F:=F) (b,Stack.zero)) :=
  Bill.fit (fun x => (x.1,b,Stack.zero)) (by circuit) fun h => ⟨h.1.symm,h.2⟩

theorem pay_probe : Bill F (probe (F:=F)) :=
  fork (by circuit) (pay_bypass true)
    (fork (by circuit) pay_scan (pay_bypass false))

theorem pay_run : Bill F (Engine.run (probe (F:=F))) := Engine.pay pay_probe

end NR15.Root.DNS.Sparse
