import GMP.Outer.CheckParams
import GMP.Reduction.Array

/-!
# The checked outer program

A live board contains the graph and the current selection mask. Every
successful update replaces that mask and hands the board to the next
iteration. A short call can be followed by a fresh probe. Its answer is
only a bit. The long calls use an explicit stop flag.

The three subroutines must be checked uniform programs in their own
right. There is no oracle instruction in the outer program.
-/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Board := GMP.Input × Array Bool
abbrev Packet := Board × Bool
abbrev Code (X Y : Type) := Routine (ZMod 2) X Y

structure Backend where
  table : Code (Params × Board) Packet
  probe : Code (ℕ × Board) Packet
  next : Code Board Packet

variable (p : Backend)

/-- A true flag from a table means the cap was reached. A true flag from a
probe means another shortest gain exists. A true flag from the resulting
control step ends this layer. -/
def afterTable (ℓ : ℕ) (z : Packet) : Run Packet :=
  branch (ret z.2)
    (fun _ => ret (z.1,false))
    (fun _ => Cost.bind (p.probe.run (ℓ,z.1)) fun q =>
      Cost.bind (Cost.neg q.2) fun stop => ret (q.1,stop))

def visit (a : Params) (s : Board) : Run Packet :=
  Cost.bind (p.table.run (a,s)) (afterTable p a.1)

def visits (a : Params) (fuel : ℕ) (s : Board) :=
  repeatUntil fuel (fun _ => visit p a) s

def lengthAt (i : ℕ) := Cost.bind (Cost.mul 2 i) fun j => Cost.add j 3

def fuel (n : ℕ) := Cost.bind (Cost.div n 2) fun q => Cost.add q 1

def phase (i : ℕ) (s : Board) :=
  Cost.bind (lengthAt i) fun ℓ =>
  Cost.bind (configure s.1.1 ℓ) fun a =>
  Cost.bind (fuel s.1.1) fun f =>
  visits p a f s

def short (s : Board) :=
  Cost.bind (count s.1.1) fun k => loop k (phase p) s

def terminal (s : Board) :=
  Cost.bind (fuel s.1.1) fun f => repeatUntil f (fun _ => p.next.run) s

def reduceRun (x : GMP.Input) :=
  Cost.bind (Greedy.routine.run x) fun s =>
  Cost.bind (short p s) fun t =>
  Cost.bind (terminal p t) fun z =>
  ret z.2

theorem lengthAt_eq (i : ℕ) : lengthAt i = (Driver.dist (i+1),3) := by
  simp only [lengthAt,Cost.bind,Cost.mul,Cost.add,Driver.dist,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

theorem fuel_eq (n : ℕ) : fuel n = (n/2+1,3) := rfl

section Syntax

local notation "K" => ZMod 2

theorem checkedAfter {E : Type} {ℓ : E → ℕ} (hl : View K ℓ) :
    Checked K (fun z : E × Packet => keep z.1 (afterTable p (ℓ z.1) z.2)) := by
  unfold afterTable
  apply branchKeep
  · exact .value .bit (.snd (.snd .arg))
  · exact .value (.split .arg (.comp .fst (.save .bit (.lit .bit false))))
  have m : Move K (fun z : E × Packet => (z.1,ℓ z.1,z.2.1)) :=
    .comp (.save .index (.comp (.fst .arg) hl))
      (.comp (.split (.split .arg .fst) .arg) (.comp swapLast .assoc))
  have call := Checked.input m (Checked.frame p.probe.checked)
  have finish : Checked K (fun z : E × Packet => keep z.1
      (Cost.bind (Cost.neg z.2.2) fun stop => ret (z.2.1,stop))) := by
    apply letKeep
    · exact .neg (.snd (.snd .arg))
    exact .value (.comp (.split (.split .arg .fst) .arg) .assoc)
  exact Checked.pipe call finish

theorem checkedVisit :
    Checked K (fun z : ℕ × (Params × ℕ) × Board =>
      Greedy.carried z.2.1 (visit p z.2.1.1 z.2.2)) := by
  apply exposeFlag
  have m : Move K (fun z : ℕ × (Params × ℕ) × Board =>
      (z.2.1,z.2.1.1,z.2.2)) := by certify_cost
  exact Checked.input m (Checked.pipe (Checked.frame p.table.checked)
    (checkedAfter p (ℓ := fun z : Params × ℕ => z.1.1) (.fst (.fst .arg))))

theorem checkedVisits :
    Checked K (fun z : (Params × ℕ) × Board => visits p z.1.1 z.1.2 z.2) := by
  have sweep := Greedy.checkedUntil (bound := fun z : Params × ℕ => z.2)
    (body := fun _ (z : Params × ℕ) => visit p z.1) (.snd .arg) (checkedVisit p)
  exact Checked.output sweep .snd

theorem exprLength : Expr K lengthAt := by certify_cost

theorem exprFuel : Expr K fuel := by certify_cost

theorem checkedPhase : Checked K (fun z : ℕ × Board => phase p z.1 z.2) := by
  unfold phase
  apply letChecked
  · exact .input (.fst .arg) exprLength
  let T := (ℕ × Board) × ℕ
  have setup := checkedConfigure (F := K) (n := fun z : T => z.1.2.1.1) (ℓ := fun z => z.2)
    (by certify_cost) (.snd .arg)
  have rest : Checked K (fun z : T × Params =>
      Cost.bind (fuel z.1.1.2.1.1) fun f => visits p z.2 f z.1.1.2) := by
    apply letChecked
    · exact .input (by certify_cost) exprFuel
    have m : Move K (fun z : (T × Params) × ℕ =>
        ((z.1.2,z.2),z.1.1.1.2)) := by certify_cost
    exact .input m (checkedVisits p)
  exact Checked.pipe setup rest

theorem checkedShort : Checked K (short p) := by
  have compute := checkedCount (F := K) (n := fun z : Board => z.1.1) (.fst (.fst .arg))
  have step : Checked K (fun z : ℕ × ℕ × Board =>
      keep z.2.1 (phase p z.1 z.2.2)) :=
    Checked.input swapFirst (Checked.frame (checkedPhase p))
  have sweep := checkedLoop (n := fun k : ℕ => k)
    (body := fun i (_ : ℕ) => phase p i) .arg step
  exact Checked.pipe compute (.input .swap (.output sweep .snd))

theorem checkedTerminal : Checked K (terminal p) := by
  unfold terminal
  apply letChecked
  · exact .input (.fst (.fst .arg)) exprFuel
  have step : Checked K (fun z : ℕ × ℕ × Board =>
      Greedy.carried z.2.1 (p.next.run z.2.2)) :=
    exposeFlag (Checked.input .snd (Checked.frame p.next.checked))
  have sweep := Greedy.checkedUntil (bound := fun f : ℕ => f)
    (body := fun _ (_ : ℕ) => p.next.run) .arg step
  exact .input .swap (.output sweep .snd)

theorem checkedReduceRun : Checked K (reduceRun p) :=
  .pipe Greedy.routine.checked (.pipe (checkedShort p)
    (.pipe (checkedTerminal p) (.value .snd)))

end Syntax

def reduced : GMP.Solver := ⟨reduceRun p, checkedReduceRun p⟩

/-- One uniform public pseudocode routine, including the reduction and lift. -/
def solver : GMP.Solver := Reduction.ArrayCode.publicSolver (reduced p)

end GMP.Outer
