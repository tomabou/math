import FastLDMI.ClosedPricing.Solve
import FastLDMI.External.Main

/-! Initialize a fresh flat store and a fresh three-reference working record before the sweep. No cost is attached to a record by its caller. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

def loadCopy : List Steps.Event := [.load,.jump]
def startFill : List Steps.Event := [.jump]
def publish : List Steps.Event := [.allocate,.store,.store,.store,.store,.jump]

def copy (v : Axis V) (x : Store V K) : MM.Result (Store V K) :=
  let a := Tiny.copyColumn v x.m
  let b := Tiny.copyColumn v x.q
  let y := Tiny.copyColumn v x.nodes
  let X := Pulse.fill v v (fun _ _ => Pulse.ref (0 : K))
  ⟨⟨⟨a.val,b.val,X.val⟩,y.val⟩,
    loadCopy.length+a.time+loadCopy.length+b.time+loadCopy.length+y.time+
      startFill.length+X.time+publish.length⟩

omit [DecidableEq V] [DecidableEq K] in
theorem copy_eq (v : Axis V) (x : Store V K) :
    copy v x = ClosedActions.bill (Tiny.clone v x) := by
  simp only [copy,loadCopy,startFill,publish,List.length_cons,List.length_nil,ClosedActions.bill,
    Tiny.clone,Pulse.bind_val,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val]
  congr 1
  omega

def setup (v : Axis V) (x : Store V K) (X B : Matrix V V K) :
    Steps.Evaluation (Tiny.Work V K × List V) :=
  ⟨(⟨x,X,B⟩,v.indices),[.allocate,.store,.store,.store,.load]⟩

variable [Fintype V]

def sweep (G : MM.Kernels) (v : Axis V) (r : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (σ : V → V) (p q : V → ℤ)
    (X B : Matrix V V K) : MM.Result (Tiny.Work V K) :=
  let c := copy v x
  let s := setup v c.value X B
  let y := Pulse.walk (Tiny.process (External.patch G 4) v r x D J σ p q) s.value.1 s.value.2
  ⟨y.val,c.cost+s.events.length+y.time⟩

theorem sweep_eq (G : MM.Kernels) (v : Axis V) (r : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (σ : V → V) (p q : V → ℤ)
    (X B : Matrix V V K) :
    sweep G v r x D J σ p q X B =
      ClosedActions.bill (Tiny.sweep (External.patch G 4) v r x D J σ p q X B) := by
  simp only [sweep,copy_eq,setup,List.length_cons,List.length_nil,ClosedActions.bill,
    Tiny.sweep,Pulse.bind_val,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val]
  congr 1
  omega

end
end FastLDMI.ClosedPricing

/-! Both the small patch and the matrix menu are fixed by the kernels. The worker takes the child requested by the actual issue procedure. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

variable [Fintype V]

def run (G : MM.Kernels) (v : Axis V) (r : Axis (V ⊕ V)) (s : ℕ)
    (Y : Bin V K) (D J : Finset V) (σ : V → V) (p q : V → ℤ)
    (z : Balance.Product V K) : Pulse (Store V K) :=
  ClosedActions.enter (Pulse.ref z.low) fun x =>
  ClosedActions.chain (Pulse.ref z.full) fun X =>
  ClosedActions.chain (Pulse.ref z.reads) fun F =>
  ClosedActions.chain (Pulse.ref z.history) fun T =>
  ClosedActions.chain (Pulse.ref x.m) fun g =>
  ClosedActions.chain (Pulse.ref Y.owner) fun owner =>
  ClosedActions.chain (Balance.duplicate v F) fun B =>
  ClosedActions.next (sweep G v r x D J σ p q X B) fun w =>
  ClosedActions.bill (balance G.menu v σ owner g T F s w)

theorem run_eq (G : MM.Kernels) (v : Axis V) (r : Axis (V ⊕ V)) (s : ℕ)
    (Y : Bin V K) (D J : Finset V) (σ : V → V) (p q : V → ℤ)
    (z : Balance.Product V K) :
    run G v r s Y D J σ p q z =
      Balance.run (Gliding.Weak.program G.menu) (External.patch G 4)
        v r s Y D J σ p q z := by
  apply ClosedActions.bill_injective
  unfold run Balance.run
  apply ClosedActions.enter_eq
  intro x
  apply ClosedActions.chain_eq
  intro X
  apply ClosedActions.chain_eq
  intro F
  apply ClosedActions.chain_eq
  intro T
  apply ClosedActions.chain_eq
  intro g
  apply ClosedActions.chain_eq
  intro owner
  apply ClosedActions.chain_eq
  intro B
  apply ClosedActions.next_eq id
  · exact sweep_eq ..
  intro w
  rw [balance_eq]
  rfl

def edit (v : Axis V) (g G : MM.Kernels) : Tiny.Edit V K :=
  fun s Y x D J σ p q => do
    let z ← Readings.issue v g s Y x σ
    run G v (v.sum v) s Y D J σ p q z

theorem edit_eq (v : Axis V) (g G : MM.Kernels) :
    edit (K:=K) v g G =
      Readings.algorithm v g (Gliding.Weak.program G.menu) (External.patch G 4) := by
  funext s Y x D J σ p q
  simp only [edit,Readings.algorithm,Balance.edit,run_eq]

end
end FastLDMI.ClosedPricing

/-! The concrete pricer takes a solver and the fixed kernels. The local patch uses parameter four as in the controller. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]

def pricer (cfg : Panel.Solver T I K) (G : MM.Kernels) : Tail.Pricer T I K :=
  Tiny.price cfg (edit cfg.both cfg.fast G)

theorem pricer_eq (cfg : Panel.Solver T I K) (G : MM.Kernels) :
    pricer cfg G =
      Readings.pricer cfg (Gliding.Weak.program G.menu) (External.patch G 4) := by
  rw [pricer,edit_eq]
  rfl

end
end FastLDMI.ClosedPricing
