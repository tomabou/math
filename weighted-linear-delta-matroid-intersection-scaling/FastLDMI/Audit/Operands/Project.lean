import FastLDMI.Global.Spoke.Assemble
import FastLDMI.Execution.Steps.Events

/-! # Which operations occur under the two local selectors in Spoke?

`Spoke.project` and `Spoke.access` are polymorphic in a projection.
Treating that projection as an arbitrary computation would be unsound.
The two finite types below describe the fields actually supplied.  A
function-valued field of a cell is a pointer. It is never run by this
copy loop. See also the separate invocation laws in Activate. -/

open LDMI
namespace FastLDMI.Audit.Operands
open Global.Spoke Steps
noncomputable section

variable {V U K A : Type}

inductive Routine (V K : Type) : Type → Type 1 where
  | engine : Routine V K (Engine V K)
  | writer : Routine V K (Writer V)

inductive Column : Type → Type 1 where
  | price : Column ℤ
  | height : Column ℕ

def Routine.slot (t : Routine V K A) (c : Cell V K) : A :=
  match t with
  | .engine => c.matrix
  | .writer => c.support

def Column.slot (t : Column A) (c : Cell V K) : V → A :=
  match t with
  | .price => c.price
  | .height => c.height

private def lookup (x : V → A) (i : V) : Evaluation A :=
  ⟨x i,[.load,.index,.fetch]⟩

def Routine.cell (t : Routine V K A) (Z : V → Cell V K) (i : V) : Evaluation A :=
  (lookup Z i).compose fun c => ⟨t.slot c,[.fetch]⟩

def Column.cell (t : Column A) (e : U → V) (m : V → V)
    (Z : V → Cell V K) (i : U) : Evaluation A :=
  (lookup e i).compose fun j =>
    (lookup m j).compose fun a =>
      (lookup Z a).compose fun c =>
        Evaluation.compose ⟨t.slot c,[.fetch]⟩ fun p => lookup p j

theorem Routine.emits (t : Routine V K A) (Z : V → Cell V K) (i : V) :
    (t.cell Z i).Emits (t.slot (Z i)) 5 := ⟨rfl,rfl⟩

theorem Column.emits (t : Column A) (e : U → V) (m : V → V)
    (Z : V → Cell V K) (i : U) :
    (t.cell e m Z i).Emits (t.slot (Z (m (e i))) (e i)) 17 := ⟨rfl,rfl⟩

private theorem uniform (c : ℕ) (a : Axis U) :
    Scan.Machine.Code.visits (fun _ => c) a.indices = a.len * (c+4) := by
  change _ = a.indices.length * _
  generalize a.indices = l
  induction l with
  | nil => simp [Scan.Machine.Code.visits]
  | cons j l ih =>
    rw [Scan.Machine.Code.visits,ih,List.length_cons,Nat.succ_mul]
    omega

theorem Routine.project_exact (t : Routine V K A) (v : Axis V)
    (Z : V → Cell V K) :
    (project v Z t.slot).val = (fun i => (t.cell Z i).value) ∧
    (project v Z t.slot).time = 4 + v.len * (5+4) :=
  ⟨rfl,congrArg (4+·) (uniform 5 v)⟩

theorem Column.access_exact (t : Column A) (a : Axis U) (e : U → V) (m : V → V)
    (Z : V → Cell V K) :
    (access a e m Z t.slot).val = (fun i => (t.cell e m Z i).value) ∧
    (access a e m Z t.slot).time = 4 + a.len * (17+4) :=
  ⟨rfl,congrArg (4+·) (uniform 17 a)⟩

end
end FastLDMI.Audit.Operands
