import FastLDMI.CounterAudit.Rules
import FastLDMI.Arms.DNS.Meld
import FastLDMI.Arms.DNS.Seed

/-! Load and merge row classes while keeping the matching size registers. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

structure State (V : Type) where
  root : Tree V
  cells : Table V
  slots : V → Status V
  rest : List V
  path : List V

def state (a : Search V) : State V := ⟨encode a.root,pack a.cells,a.slots,a.rest,a.path⟩

variable {d : Rules V} {e : Operations V}

def bring (D : Rules V) (s : Tree V) : Option V → Option V → Service V
  | none,q => ⟨(s,some ⟨q,[]⟩),pulseFee⟩
  | p,none => ⟨(s,some ⟨p,[]⟩),pulseFee⟩
  | some i,some j =>
    let a := D.check i j s
    ⟨a.result,a.time+pulseFee⟩

theorem bring_ok (h : Match d e) (s : Seg V) (p q : Option V) :
    bring d (encode s) p q = observe project (e.bring s p q) := by
  cases p <;> cases q <;> try rfl
  rw [bring,h.check]
  rfl

def combine (D : Rules V) (s : Tree V) (p q : Pin V) : Measured (Tree V × Status V) :=
  let z := bring D s p.role q.role
  let a := DNS.attach p q z.result.2
  ⟨(z.result.1,a.result),z.time+a.time+9⟩

theorem combine_ok (h : Match d e) (s : Seg V) (p q : Pin V) :
    combine d (encode s) p q = observe project (e.combine s p q) := by
  rw [combine,bring_ok h]
  rfl

variable [DecidableEq V]

def seed (D : Rules V) : List V → Tree V → Measured (Tree V × (V → Status V))
  | [],s => ⟨(s,fun _ => none),4⟩
  | i::l,s =>
    let a := D.init i s
    let q := seed D l a.result.1
    ⟨(q.result.1,Function.update q.result.2 i (paint false a.result.2)),a.time+q.time+20⟩

theorem seed_ok (h : Match d e) (l : List V) (s : Seg V) :
    seed d l (encode s) = observe project (Search.seed e l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [seed,h.init,observe,project,ih]
    rfl

def start (D : Rules V) (l : List V) (s : Tree V) : Measured (State V) :=
  let p := seed D l s
  let c := base l
  ⟨⟨p.result.1,c.result,p.result.2,l,[]⟩,p.time+c.time+15⟩

theorem start_ok (h : Match d e) (l : List V) (s : Seg V) :
    start d l (encode s) = observe state (Search.openSearch e l s) := by
  rw [start,seed_ok h,base_ok]
  rfl

def meld (D : Rules V) (a : State V) (i j y : V) (l : List V) (p q : Pin V) :
    Measured (State V) :=
  let c := append a.cells i j
  let z := combine D a.root p q
  ⟨⟨z.result.1,c.result,Search.rewriteSlots a.slots i j z.result.2,a.rest,
    Search.remnant y l z.result.2⟩,z.time+c.time+Search.tick⟩

theorem meld_ok (h : Match d e) (a : Search V) (i j y : V) (l : List V) (p q : Pin V) :
    meld d (state a) i j y l p q = observe state (Search.meld e a i j y l p q) := by
  simp only [meld,state,append_ok,combine_ok h]
  rfl

def contract (D : Rules V) (a : State V) (x y : V) (l : List V) (p q : Pin V) :=
  let i := a.cells.name x
  let j := a.cells.name y
  if (a.cells.row i).size ≤ (a.cells.row j).size then meld D a i j y l p q
  else meld D a j i y l q p

theorem contract_ok (h : Match d e) (a : Search V) (x y : V) (l : List V) (p q : Pin V) :
    contract d (state a) x y l p q = observe state (Search.contract e a x y l p q) := by
  simp only [contract,Search.contract,meld_ok h]
  dsimp only [state,pack,view]
  split <;> rfl

end Sizes
end
end FastLDMI.CounterAudit
