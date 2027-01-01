import FastLDMI.Audit.MutableLease.Shared
import FastLDMI.Blocking.Pipe.Scalar.Kit

/-! # The clear mask was actually tabulated and paid for during setup -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Blocking.Route Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
open Setup
open Scan.Machine.Code (visits)
variable {I K : Type} [LinearOrder I] [Field K] [DecidableEq K] [Fintype I]

omit [LinearOrder I] [Fintype I] in
theorem clear_visits (l : List I) :
    visits (fun _ => 1) l = 5*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [visits,List.length_cons,ih];omega

omit [LinearOrder I] in
theorem clear_count (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    (runMicro (clearCode K d) ()).Emits ∅ (4 + 5*d.len) := by
  refine ⟨(micro_exact _ _).1,?_⟩
  unfold clearCode
  rw [reinterpret]
  let p := Micro.Code.atom (K:=K) (.flag (A:=Unit × I) false)
  have x : ∀ i : I, (runMicro p ((),i)).Emits false 1 := fun _ => ⟨rfl,rfl⟩
  have h := (Evaluation.bitmap_exact d x).2
  rw [clear_visits] at h
  exact h

local notation "Nrows" => Fintype.card I

def otherSetup (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap : ℕ) (mode : Bool) :=
  let y := Setup.labels Nrows cap
  let r := Setup.rows o h cap
  let a := slotNames Nrows cap
  let x := invoke (blankRow K o.axis) ()
  let i := invoke (identityTable K (Bank.order Nrows cap).axis) ()
  let t := invoke (omitCode K o.axis) (L,S)
  let b := prepareBands K o t.value width depth
  let v := seedLine (zone o A S L φ cap mode) a.value L b.value
  bootOps+y.cost+r.cost+a.cost+x.cost+i.cost+t.cost+b.cost+v.cost

theorem charged (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap : ℕ) (mode : Bool) :
    let t := Setup.compile o h A S L φ width depth cap mode
    let p := runMicro (clearCode K o.axis) ()
    p.Emits t.value.clear (4 + 5*o.axis.len) ∧ t.value.clear = ∅ ∧
    t.cost = p.events.length + otherSetup o h A S L φ width depth cap mode := by
  refine ⟨clear_count K _,rfl,?_⟩
  dsimp only [Setup.compile,otherSetup,Setup.emptySet]
  rw [(micro_exact _ _).2]
  simp only [invoke]
  omega

end
end FastLDMI.Audit.MutableLease
