import FastLDMI.ClosedActions.Runs
import FastLDMI.Tier.WeakPrice.Call

/-! Combining two calculations stores their two route references. The allocation and publication of both records fit the original 15 ticks of Tier.Weak.link. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

abbrev Pair (V K : Type) := Route V K × Route V K
abbrev PairResult (V K : Type) := Store V K × Pair V K

def dual (v : Axis V) (β : MM.Bank) (p : Pair V K) : Gliding.Weak.Action V K :=
  Tier.Weak.compose (route v β p.1) (route v β p.2)

def pairResult (v : Axis V) (β : MM.Bank) (z : PairResult V K) :
    Store V K × Gliding.Weak.Action V K := (z.1,dual v β z.2)

def bindPair (f u : Piece V K) : Steps.Evaluation (PairResult V K) :=
  let x := u.1
  let p := f.2
  let q := u.2
  ⟨(x,p,q),[.load,.load,.load,.load,.load,.load,
    .allocate,.store,.store,.allocate,.store,.store,.store,.jump,.load]⟩

omit [DecidableEq K] in
theorem bindPair_eq (v : Axis V) (β : MM.Bank) (f u : Piece V K) :
    let z := bindPair f u
    let k := Tier.Weak.link (piece v β f) (piece v β u)
    pairResult v β z.value = k.val ∧ z.events.length = k.time := ⟨rfl,rfl⟩

def two (β : MM.Bank) (v : Axis V) (x : Store V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (t r : Finset V) (b : ℕ) :
    MM.Result (PairResult V K) :=
  let f := program β v x mate owner g t b
  let y := Pulse.fst f.val
  let u := program β v y.val mate owner g r b
  let z := bindPair f.val u.val
  ⟨z.value,f.time+1+(y.time+1+(u.time+1+z.events.length))⟩

theorem two_eq (β : MM.Bank) (v : Axis V) (x : Store V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (t r : Finset V) (b : ℕ) :
    interpret (pairResult v β) (two β v x mate owner g t r b) =
      bill (Tier.Weak.two (Gliding.Weak.program β) v x mate owner g t r b) := by
  simp only [bill,Tier.Weak.two,Pulse.bind_time,Pulse.bind_val,
    ← program_time,← program_value]
  rfl

end
end FastLDMI.ClosedActions

/-! Both color masks and both actual flight actions. Only the code closes over parameters of this procedure. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def chain {A B : Type} (p : Pulse A) (k : A → MM.Result B) : MM.Result B :=
  let y := k p.val
  ⟨y.value,p.time+1+y.cost⟩

theorem chain_eq {A B C : Type} (g : B → C) (p : Pulse A)
    (k : A → MM.Result B) (f : A → Pulse C)
    (e : ∀ a, interpret g (k a) = bill (f a)) :
    interpret g (chain p k) = bill (p >>= f) :=
  congrArg (fun z : MM.Result C => MM.Result.mk z.value (p.time+1+z.cost)) (e p.val)

def lower (β : MM.Bank) (v : Axis V) (x : Store V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    MM.Result (PairResult V K) :=
  chain (Pulse.ref x.q) fun q =>
  chain (Tier.Weak.color v q t true) fun l =>
  chain (Tier.Weak.color v q t false) fun r =>
  two β v x mate owner g l r b

theorem lower_eq (β : MM.Bank) (v : Axis V) (x : Store V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    interpret (pairResult v β) (lower β v x mate owner g t b) =
      bill (Tier.Weak.lower (Gliding.Weak.program β) v x mate owner g t b) := by
  unfold lower Tier.Weak.lower
  apply chain_eq
  intro q
  apply chain_eq
  intro l
  apply chain_eq
  intro r
  exact two_eq ..

def exportResult (v : Axis V) (t : Finset V) (q : V → ℤ)
    (w : PairResult V K) : Pulse (PairResult V K) := do
  let y ← Pulse.fst w
  let f ← Pulse.snd w
  let z ← Tier.Weak.unload v t q y
  Pulse.join z f

omit [DecidableEq K] in
theorem exportResult_eq (v : Axis V) (β : MM.Bank) (t : Finset V) (q : V → ℤ)
    (w : PairResult V K) :
    interpret (pairResult v β) (bill (exportResult v t q w)) =
      bill (Tier.Weak.exportResult v t q (pairResult v β w)) := rfl

end
end FastLDMI.ClosedActions
