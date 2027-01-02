import NR15.Root.Ballot

/-! A dense probe first checks the colors, then computes the forced
ratio by cancellation, and finally queries the interval table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F : Type} [Field F] [DecidableEq F]

def skip (z : Call F) := decide (z.2.1 = 0) || decide (z.2.2 = 0)
def eligible (z : Call F) := decide (color z = (view z).1.2 (right z))

def bypass (g : Report) : Engine.Probe (Data F) :=
  fun z y t => y = (z.1,g) ∧ 1 ≤ t

def count : Row (Call F) (Call F × F) :=
  fun z y t => y = (z,scale z) ∧ 1 ≤ t ∧ ((sample z).1:ℝ) ≤ t

def job (z : Call F) (q : F) : Job F :=
  (side (view z).2.2.1 (color z),(left z,right z,q),(sample z).1,(view z).2.2.2)
def send (z : Call F) (q : F) := (job z q,side z.1.2 (color z))
def finish (z : Call F) (s : Work) : Reply (Data F) :=
  ((view z,put z.1.2 (color z) s.1),
    if s.2.2.1 < (sample z).1 then (true,s.2.2) else (false,Stack.zero))

def scan : Row (Call F × F) (Reply (Data F)) :=
  fun z y t => 1 ≤ t ∧ ∃ s d, RangeCheck.Scan (send z.1 z.2) s d ∧ d ≤ t ∧ y = finish z.1 s

def reject : Row (Call F × F) (Reply (Data F)) :=
  fun z y t => y = (z.1.1,false,Stack.zero) ∧ 1 ≤ t

def yes : Engine.Probe (Data F) :=
  fun z y t => count z (z,scale z) t ∧
    Fork (fun x => decide (x.2 = 0)) reject scan (z,scale z) y t

def probe : Engine.Probe (Data F) :=
  Fork skip (bypass blank) (Fork eligible yes (bypass (false,Stack.zero)))

theorem pay_count : Bill F (count (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  exact (Paid.input.pair (paid_scale a (fun i => (h i).2.1) (fun i => (h i).2.2))).congr
    (fun i => (h i).1.symm)

theorem pay_scan : Bill F (scan (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose s d p q r using fun i => (h i).2
  have z : Budget T := fun i => (h i).1
  have g := ((show Fixed F (fun v : Call F × F => send v.1 v.2) by circuit).paid a z).seq
    ((RangeCheck.paid.paid p).mono q)
  let f := fun x : (Call F × F) × Work => finish x.1.1 x.2
  exact ((Paid.input.pair g).thenFixed (show Fixed F f by unfold f; circuit) z).congr
    fun i => (r i).symm

theorem pay_yes : Bill F (yes (F:=F)) := by
  have p : Bill F (reject (F:=F)) :=
    Bill.fit (fun x => (x.1.1,false,Stack.zero)) (by circuit) fun h => ⟨h.1.symm,h.2⟩
  exact pay_count.chain (fork (p:=fun x : Call F × F => decide (x.2 = 0)) (by circuit) p pay_scan)
    fun {x _ _} h => ⟨(x,scale x),h.1,h.2⟩

theorem pay_bypass (b : Bool) : Bill F (bypass (F:=F) (b,Stack.zero)) :=
  Bill.fit (fun x => (x.1,b,Stack.zero)) (by circuit) fun h => ⟨h.1.symm,h.2⟩

theorem pay_probe : Bill F (probe (F:=F)) :=
  fork (by circuit) (pay_bypass true)
    (fork (by circuit) pay_yes (pay_bypass false))

theorem pay_run : Bill F (Engine.run (probe (F:=F))) := Engine.pay pay_probe

end NR15.Root.DNS.Many
