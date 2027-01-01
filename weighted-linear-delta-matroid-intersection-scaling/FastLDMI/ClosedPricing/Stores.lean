import FastLDMI.ClosedActions.Call
import FastLDMI.Tier.Readings.Price

/-! Both store transfers in the pricing program read four handles, perform two table operations and publish a fresh flat four-handle result. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K]

/-- The input tuple represents the four local registers of one invocation. -/
def fetch (x : Store V K) :
    Steps.Evaluation ((V → ℤ) × Matrix V V K × (V → V) × (V → Twig V K)) :=
  ⟨(x.q,x.B,x.m,x.nodes),[.load,.load,.load,.load,.jump]⟩

def commit (m : V → V) (n : V → Twig V K) (q : V → ℤ) (B : Matrix V V K) :
    Steps.Evaluation (Store V K) :=
  ⟨⟨⟨m,q,B⟩,n⟩,[.jump,.allocate,.store,.store,.store,.store]⟩

def loadStore (v : Axis V) (t : Finset V) (x : Store V K)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) : MM.Result (Store V K) :=
  let s := fetch x
  let q := Tier.Weak.loadQ v t s.value.1 p b
  let B := Tier.Weak.loadX v s.value.2.1 F
  let z := commit s.value.2.2.1 s.value.2.2.2 q.val B.val
  ⟨z.value,s.events.length+q.time+ClosedActions.switch.length+B.time+z.events.length⟩

theorem loadStore_eq (v : Axis V) (t : Finset V) (x : Store V K)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :
    loadStore v t x p F b = ClosedActions.bill (Tier.Weak.load v t x p F b) := by
  simp only [loadStore,fetch,commit,ClosedActions.switch,List.length_cons,List.length_nil,
    ClosedActions.bill,Tier.Weak.load,Pulse.bind_val,Pulse.bind_time,
    Pulse.ref_val,Pulse.ref_time]
  congr 1
  omega

def unloadStore (v : Axis V) (t : Finset V) (q : V → ℤ) (x : Store V K) :
    MM.Result (Store V K) :=
  let s := fetch x
  let p := Tier.Weak.restoreQ v t q s.value.1
  let B := Tier.Weak.restoreX v t s.value.2.1
  let z := commit s.value.2.2.1 s.value.2.2.2 p.val B.val
  ⟨z.value,s.events.length+p.time+ClosedActions.switch.length+B.time+z.events.length⟩

theorem unloadStore_eq (v : Axis V) (t : Finset V) (q : V → ℤ) (x : Store V K) :
    unloadStore v t q x = ClosedActions.bill (Tier.Weak.unload v t q x) := by
  simp only [unloadStore,fetch,commit,ClosedActions.switch,List.length_cons,List.length_nil,
    ClosedActions.bill,Tier.Weak.unload,Pulse.bind_val,Pulse.bind_time,
    Pulse.ref_val,Pulse.ref_time]
  congr 1
  omega

end
end FastLDMI.ClosedPricing

/-! The two nested pairs and the outer pair are explicitly allocated after the three table traversals. The inputs to each traversal are the same table references as in the split procedure. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}

def select : List Steps.Event := [.load,.load,.jump]
def switchTable : List Steps.Event := [.jump]

def deliver (a : V → V) (b : V → Balance.Moment V) (f : V → Bool) (c : V → V) :
    Steps.Evaluation (Balance.Groups V × RestorePrice.Move V) :=
  ⟨(⟨a,b⟩,⟨f,c⟩),[.jump,.allocate,.store,.store,.allocate,.store,.store,
    .allocate,.store,.store]⟩

def classify (v : Axis V) (p : V → Option (Balance.Cut V)) (u y : V → V)
    (d : Balance.Groups V) (f : V → Bool) :
    MM.Result (Balance.Groups V × RestorePrice.Move V) :=
  let k := d.key
  let t := d.tick
  let a := Pulse.tab v (Balance.keyCode k u y f)
  let b := Pulse.tab v (Balance.tickCode p k t f)
  let c := Pulse.tab v (Balance.otherCode k u)
  let z := deliver a.val b.val f c.val
  ⟨z.value,select.length+a.time+switchTable.length+b.time+switchTable.length+
    c.time+z.events.length⟩

theorem classify_eq (v : Axis V) (p : V → Option (Balance.Cut V)) (u y : V → V)
    (d : Balance.Groups V) (f : V → Bool) :
    classify v p u y d f = ClosedActions.bill (Balance.classify v p u y d f) := by
  simp only [classify,select,switchTable,deliver,List.length_cons,List.length_nil,
    ClosedActions.bill,Balance.classify,Pulse.bind_val,Pulse.bind_time,
    Pulse.ref_val,Pulse.ref_time,Pulse.join]
  congr 1
  omega

end
end FastLDMI.ClosedPricing
