import FastLDMI.CounterAudit.Meld
import FastLDMI.Arms.DNS.Commands

/-! Use cached sizes at resolution and contraction, including nested command branches. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

inductive Decision (V : Type)
  | stop (s : Option (List V))
  | step (a : State V) (t : ℕ)

def decision : Search.Command V → Decision V
  | .stop s => .stop s
  | .step a t => .step (state a) t

variable [DecidableEq V] {d : Rules V} {e : Operations V}

def edit (a : State V) (i : V) (v : Status V) (r l : List V) : State V :=
  ⟨a.root,a.cells,Function.update a.slots i v,r,l⟩

def resume (a : State V) : Decision V :=
  match a.rest with
  | [] => .stop none
  | x::r =>
    match a.slots (a.cells.name x) with
    | none => .step (edit a (a.cells.name x) none r []) Search.tick
    | some v => .step (edit a (a.cells.name x) (some ⟨v.pin,true⟩) r [x]) Search.tick

theorem resume_ok (a : Search V) : resume (state a) = decision a.resumeSearch := by
  simp only [resume,Search.resumeSearch,state,pack]
  cases a.rest with
  | nil => rfl
  | cons x r =>
    dsimp only
    cases a.slots (a.cells.name x) <;> rfl

def resolve (a : State V) (m : ℕ) (x : V) (l : List V) : Decision V :=
  let u := a.cells.row (a.cells.name x)
  if u.size < m then .stop (some u.data)
  else .step (edit a (a.cells.name x) none a.rest l) Search.tick

theorem resolve_ok (a : Search V) (m : ℕ) (x : V) (l : List V) :
    resolve (state a) m x l = decision (a.resolve m x l) := by
  simp only [resolve,Search.resolve,state,pack,view]
  split <;> rfl

def back (D : Rules V) (a : State V) (x : V) (p : Pin V) : List V → Decision V
  | [] => .stop none
  | y::l =>
    match a.slots (a.cells.name y) with
    | none => .stop none
    | some v =>
      let c := contract D a x y l p v.pin
      .step c.result c.time

theorem back_ok (h : Match d e) (a : Search V) (x : V) (p : Pin V) (l : List V) :
    back d (state a) x p l = decision (Search.loopBack e a x p l) := by
  cases l with
  | nil => rfl
  | cons y l =>
    simp only [back,Search.loopBack,contract_ok h]
    dsimp only [state,pack]
    cases a.slots (a.cells.name y) <;> rfl

def target (D : Rules V) (a : State V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) : Decision V :=
  if a.cells.name i = a.cells.name x then
    .step (edit a (a.cells.name x) (some ⟨⟨p,r⟩,true⟩) a.rest a.path) Search.tick
  else
    match a.slots (a.cells.name i) with
    | none => .step (edit a (a.cells.name x) none a.rest l) Search.tick
    | some v =>
      if v.onPath then back D a x ⟨p,i::r⟩ l
      else .step (edit a (a.cells.name i) (some ⟨v.pin,true⟩) a.rest (i::x::l)) Search.tick

theorem target_ok (h : Match d e) (a : Search V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) :
    target d (state a) x l p i r = decision (Search.target e a x l p i r) := by
  simp only [target,Search.target,back_ok h]
  dsimp only [state,pack]
  split
  · rfl
  cases a.slots (a.cells.name i) with
  | none => rfl
  | some v =>
    dsimp only
    cases v.onPath <;> rfl

def command (D : Rules V) (m : ℕ) (a : State V) : Decision V :=
  match a.path with
  | [] => resume a
  | x::l =>
    match a.slots (a.cells.name x) with
    | none => .stop none
    | some v =>
      match v.pin.need with
      | [] => resolve a m x l
      | i::r => target D a x l v.pin.role i r

theorem command_ok (h : Match d e) (m : ℕ) (a : Search V) :
    command d m (state a) = decision (Search.command e m a) := by
  simp only [command,Search.command,resume_ok,resolve_ok,target_ok h]
  dsimp only [state,pack]
  cases a.path with
  | nil => rfl
  | cons x l =>
    dsimp only
    cases a.slots (a.cells.name x) with
    | none => rfl
    | some v =>
      dsimp only
      cases v.pin.need <;> rfl

end Sizes
end
end FastLDMI.CounterAudit
