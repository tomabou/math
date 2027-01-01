import FastLDMI.PressAudit.Column
import FastLDMI.PressAudit.Plan
import FastLDMI.Egret.Values

/-! Every read of the gathered argument in Egret's move, load, dispatch and evaluate. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder Crag

/-- The caller supplies a direct array read or a concrete register
sequence of the same length. -/
def Reads (r : V → Count K) (x : V → K) := ∀ i, r i = charge (Pulse.read x i)

theorem reads (p : V → U) (x : Column U W K) :
    Reads (fun i => events (x.gather p i)) (x.view ∘ p) :=
  x.gather_ok p

def move (ι : V → H) (r : V → Count K) (i : V) := do
  let j ← charge (Pulse.read ι i)
  let y ← r i
  let b ← charge (Pulse.join j y)
  charge (Pulse.ref (some b))

theorem move_ok (ι : V → H) {r : V → Count K} {x : V → K} (h : Reads r x) (i : V) :
    move ι r i = charge (Egret.move ι x i) := by
  unfold move
  simp only [h i]
  rfl

variable [DecidableEq H]

def load (ι : V → H) (l : List V) (r : V → Count K) (z : H → K) :=
  roll l (move ι r) z (fun a b => charge (Heron.Write.store a b))

theorem load_ok (ι : V → H) (l : List V) {r : V → Count K} {x : V → K} (h : Reads r x)
    (z : H → K) : load ι l r z = charge (Egret.load ι l x z) := by
  have e : move ι r = (fun i => charge (Egret.move ι x i)) := funext (move_ok ι h)
  rw [load,e]
  exact roll_charge l (Egret.move ι x) z Heron.Write.store

variable [Field K]

def dispatch (ι : V → H) (p : Plan H K) (l : List V) (z : H → K) (r : V → Count K) := do
  let y ← load ι l r z
  let b ← p.run y
  let _ ← charge (Egret.reset ι l y)
  charge (Pulse.ref b)

theorem dispatch_ok (C : Context V H K) {T : Folio V H K} {p : Plan H K}
    (e : Represents p T) (l : List V) (z : H → K) {r : V → Count K} {x : V → K}
    (h : Reads r x) :
    denotes series (dispatch C.embed p l z r) = charge (Egret.dispatch C T l z x) := by
  rw [dispatch,Egret.dispatch,load_ok _ _ h]
  apply denotes_then
  intro y
  apply denotes_bind (e y)
  intro b
  apply denotes_then
  intro _
  rfl

/-- Data held by the installed Egret closure. The two ranges can differ. -/
structure Program (V H K : Type) where
  embed : V → H
  plan : Plan H K
  input : List V
  zero : H → K
  blank : V
  pivot : V
  scale : V → K
  output : List V

variable [DecidableEq V] [DecidableEq K]

def Program.run (c : Program V H K) (r : V → Count K) := do
  let e ← r c.pivot
  let a ← charge (Pulse.read c.scale c.pivot)
  let b ← charge (Pulse.finv a)
  let d ← charge (Pulse.fmul e b)
  let t ← dispatch c.embed c.plan c.input c.zero r
  let Y ← charge (Pulse.fst t)
  let S ← charge (Pulse.snd t)
  let y ← charge (Egret.output c.output Y c.blank d)
  charge (Pulse.join y S)

def Operates (c : Program V H K) (m : Heavy.Machine V K) :=
  ∀ (r : V → Count K) (x : V → K), Reads r x →
    denotes signal (c.run r) = charge (m.up x)

theorem evaluate_ok (C : Context V H K) {T : Folio V H K} {p : Plan H K}
    (e : Represents p T) (l : List V) (z : H → K) (k i : V) (f : V → K) (A : List V)
    {r : V → Count K} {x : V → K} (h : Reads r x) :
    let c : Program V H K := ⟨C.embed,p,l,z,k,i,f,A⟩
    denotes signal (c.run r) =
      charge (Egret.evaluate (Egret.dispatch C T l z) k i f A x) := by
  dsimp only
  rw [Program.run,Egret.evaluate]
  dsimp only
  rw [h i]
  apply denotes_then
  intro _
  apply denotes_then
  intro _
  apply denotes_then
  intro _
  apply denotes_then
  intro _
  apply denotes_bind (dispatch_ok C e l z h)
  intro _
  rfl

end
end FastLDMI.PressAudit
