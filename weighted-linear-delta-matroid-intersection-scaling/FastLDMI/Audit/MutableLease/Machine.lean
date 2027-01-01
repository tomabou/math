import FastLDMI.Audit.MutableLease.Trace
import FastLDMI.Audit.MutableLease.Clear
import FastLDMI.Audit.Epoch.Evaluate

/-! # Include the single real construction of the shared mask -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

open Setup
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric (Table Service)
variable {V B K D : Type} [Field K] [DecidableEq K] {N width depth cap batch lim : ℕ}
    {U : Service N V B K} {o : Arms.Dag.Order (Fin N)} {h : DenseRow o}
    {A : Table N K} {S L : Finset (Fin N)} {φ : Fin N → Fin N}
    {mode : Bool} {back : Backend A} {bs : List (Bid D (Fin N) K)}
    {data : LocalData (Fin N) K} {y : EpochAudit.Output N D K}
    {r r' : MM.Result (List (Table N K))}


abbrev AuditLog (N cap : ℕ) (D K : Type) [Field K] [DecidableEq K] :=
  Account (Fin N) (Bank.Label (Fintype.card (Fin N)) cap) K
    (Decision (Fin N) D × Resolution D (Fin N) K)

def Run (data : LocalData (Fin N) K) (U : Service N V B K)
    (o : Arms.Dag.Order (Fin N)) (h : DenseRow o)
    (A : Table N K) (S L : Finset (Fin N)) (φ : Fin N → Fin N)
    (width depth cap batch lim : ℕ) (mode : Bool) (back : Backend A)
    (bs : List (Bid D (Fin N) K)) (p : AuditLog N cap D K)
    (r : MM.Result (List (Table N K))) :=
  let kit := Setup.compile o h A S L φ width depth cap mode
  let w := lagZone o A S L φ cap mode back
  Stream data U w kit.value.names kit.value.masks cap batch lim bs p r

def result (o : Arms.Dag.Order (Fin N)) (h : DenseRow o)
    (A : Table N K) (S L : Finset (Fin N)) (φ : Fin N → Fin N)
    (width depth cap : ℕ) (mode : Bool) (p : AuditLog N cap D K) : EpochAudit.Output N D K :=
  let boot := otherSetup o h A S L φ width depth cap mode
  let mask := runMicro (clearCode K o.axis) ()
  ⟨p.value,callWith 8 + boot + fields 8 + callWith 8 + p.other + produce 1 +
    mask.events.length + p.charge mask.value⟩

theorem result_eq (o : Arms.Dag.Order (Fin N)) (h : DenseRow o)
    (A : Table N K) (S L : Finset (Fin N)) (φ : Fin N → Fin N)
    (width depth cap : ℕ) (mode : Bool) (p : AuditLog N cap D K) :
    let t := Setup.compile o h A S L φ width depth cap mode
    result o h A S L φ width depth cap mode p = engage t (p.total t.value.clear) := by
  dsimp only [result,engage,Account.total]
  have a := charged o h A S L φ width depth cap mode
  rw [a.1.1,a.2.2]
  congr 1
  omega

variable {p q : AuditLog N cap D K}

theorem Run.unique (a : Run data U o h A S L φ width depth cap batch lim mode back bs p r)
    (b : Run data U o h A S L φ width depth cap batch lim mode back bs q r') :
    p = q ∧ r = r' :=
  Stream.unique a b

theorem Run.sound (a : Run data U o h A S L φ width depth cap batch lim mode back bs p r) :
    Evaluate data U o h A S L φ width depth cap batch lim mode back bs
      (result o h A S L φ width depth cap mode p) r ∧
    p.Valid (runMicro (clearCode K o.axis) ()).value ∧ p.layers.length = depth := by
  have e := charged o h A S L φ width depth cap mode
  have g := Stream.sound e.2.1 a
  refine ⟨⟨_,g.1,result_eq ..⟩,?_,?_⟩
  · rw [e.1.1]
    exact g.2.1
  rw [g.2.2,Setup.compile_value]
  exact Bank.rows_length ..

theorem evaluate_iff :
    Evaluate data U o h A S L φ width depth cap batch lim mode back bs y r ↔
      ∃! p, Run data U o h A S L φ width depth cap batch lim mode back bs p r ∧
        y = result o h A S L φ width depth cap mode p := by
  constructor
  · rintro ⟨v,g,rfl⟩
    have e := charged o h A S L φ width depth cap mode
    obtain ⟨p,a,rfl⟩ := from_live e.2.1 g
    exact ⟨p,⟨a,(result_eq ..).symm⟩,fun _ b => (Stream.unique b.1 a).1⟩
  rintro ⟨p,⟨a,rfl⟩,_⟩
  exact a.sound.1

end
end FastLDMI.Audit.MutableLease
