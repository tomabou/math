import FastLDMI.DNSClock.Query

namespace FastLDMI.DNSClock
open Arms Arms.DNS CounterAudit
open CounterAudit.Sizes
open FastLDMI.Arms.Dag (Measured)

noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V]

/-! The two DNS searches issue their own queries. A mode holds matrix and table
references, vertices and counters. There is no externally supplied operation or fee. -/

section

inductive Mode (V K : Type) where
  | high (B : Matrix V V K) (mate : V → V) (adj : V → Sized V) (n : ℕ)
  | low (B : Matrix V V K) (root : V → Bool) (F : V → Stamp V)
      (mate : V → V) (adj : V → Sized V) (n : ℕ)

def highCompare (B : Matrix V V K) (a : V → Sized V) (n : ℕ) (i j : V)
    (s : Sizes.Tree V) : Service V :=
  let v := vote B i j (a j).data
  let r := collect B i j v.result.1 (n+1) s
  ⟨(r.result.1,if n < r.result.2.size then none else some ⟨some j,r.result.2.data⟩),
    v.time+r.time+24⟩

def lowCompare (B : Matrix V V K) (F : V → Stamp V)
    (a : V → Sized V) (n : ℕ) (i j : V) (s : Sizes.Tree V) : Service V :=
  if (F j).depth < (F i).depth then
    ⟨(s,some ⟨some j,(a i).data⟩),discardFee⟩
  else if (F i).depth < (F j).depth then
    ⟨(s,some ⟨some i,(a j).data⟩),discardFee⟩
  else
    let y := collect B i j (ratio B F i j) (6*n+1) s
    ⟨(y.result.1,some ⟨some j,y.result.2.data⟩),y.time+equalFee⟩

def rules : Mode V K → Rules V
  | .high B m a n => ⟨Sizes.highSeed n m a,highCompare B a n⟩
  | .low B r F m a n => ⟨Sizes.lowSeed B r F m a,lowCompare B F a n⟩

theorem high_eq (B : Matrix V V K) (m : V → V) (a : V → Sized V) (n : ℕ) :
    rules (.high B m a n) = Sizes.high B m a n := by
  have e : highCompare B a n = Sizes.highCompare B a n := by
    funext i j s
    simp only [highCompare,Sizes.highCompare,collect_eq]
  rw [rules,e];rfl

theorem low_eq (B : Matrix V V K) (r : V → Bool) (F : V → Stamp V)
    (m : V → V) (a : V → Sized V) (n : ℕ) :
    rules (.low B r F m a n) = Sizes.low B r F m a n := by
  have e : lowCompare B F a n = Sizes.lowCompare B F a n := by
    funext i j s
    simp only [lowCompare,Sizes.lowCompare,collect_eq]
  rw [rules,e];rfl

end

/-! Instructions return a measured stop or a measured next state. The next state
contains no timing data. The mathematical map seen compares these returns with
the previous representation only in the correctness statements. -/

section

inductive Action (V : Type) where
  | stop (s : Option (List V))
  | next (a : Sizes.State V)

abbrev Instruction (V : Type) := Measured (Action V)

def seen : Sizes.Decision V → Instruction V
  | .stop s => ⟨.stop s,Search.tick⟩
  | .step a u => ⟨.next a,u⟩

def resume (a : Sizes.State V) : Instruction V :=
  match a.rest with
  | [] => ⟨.stop none,Search.tick⟩
  | x::r =>
    let i := a.cells.name x
    match a.slots i with
    | none => ⟨.next (Sizes.edit a i none r []),Search.tick⟩
    | some v => ⟨.next (Sizes.edit a i (some ⟨v.pin,true⟩) r [x]),Search.tick⟩

def resolve (a : Sizes.State V) (m : ℕ) (x : V) (l : List V) : Instruction V :=
  let i := a.cells.name x
  let u := a.cells.row i
  if u.size < m then ⟨.stop (some u.data),Search.tick⟩
  else ⟨.next (Sizes.edit a i none a.rest l),Search.tick⟩

/-- The only nonconstant step issues one contraction, which already pays
Search.tick, in addition to its two subcalls. -/
def cast (D : Mode V K) (a : Sizes.State V) (x y : V)
    (l : List V) (p q : Pin V) : Instruction V :=
  let r := Sizes.contract (rules D) a x y l p q
  ⟨.next r.result,r.time⟩

def back (D : Mode V K) (a : Sizes.State V) (x : V)
    (p : Pin V) : List V → Instruction V
  | [] => ⟨.stop none,Search.tick⟩
  | y::l =>
    match a.slots (a.cells.name y) with
    | none => ⟨.stop none,Search.tick⟩
    | some v => cast D a x y l p v.pin

def target (D : Mode V K) (a : Sizes.State V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) : Instruction V :=
  let y := a.cells.name i
  let z := a.cells.name x
  if y = z then
    ⟨.next (Sizes.edit a z (some ⟨⟨p,r⟩,true⟩) a.rest a.path),Search.tick⟩
  else
    match a.slots y with
    | none => ⟨.next (Sizes.edit a z none a.rest l),Search.tick⟩
    | some v =>
      if v.onPath then back D a x ⟨p,i::r⟩ l
      else ⟨.next (Sizes.edit a y (some ⟨v.pin,true⟩) a.rest (i::x::l)),Search.tick⟩

def command (D : Mode V K) (m : ℕ) (a : Sizes.State V) : Instruction V :=
  match a.path with
  | [] => resume a
  | x::l =>
    match a.slots (a.cells.name x) with
    | none => ⟨.stop none,Search.tick⟩
    | some v =>
      match v.pin.need with
      | [] => resolve a m x l
      | i::r => target D a x l v.pin.role i r

theorem resume_eq (a : Sizes.State V) : resume a = seen (Sizes.resume a) := by
  simp only [resume,Sizes.resume]
  cases a.rest with
  | nil => rfl
  | cons x r =>
    dsimp only
    cases a.slots (a.cells.name x) <;> rfl

theorem resolve_eq (a : Sizes.State V) (m : ℕ) (x : V) (l : List V) :
    resolve a m x l = seen (Sizes.resolve a m x l) := by
  simp only [resolve,Sizes.resolve]
  split <;> rfl

theorem back_eq (D : Mode V K) (a : Sizes.State V) (x : V) (p : Pin V) (l : List V) :
    back D a x p l = seen (Sizes.back (rules D) a x p l) := by
  cases l with
  | nil => rfl
  | cons y l =>
    simp only [back,Sizes.back]
    cases a.slots (a.cells.name y) <;> rfl

theorem target_eq (D : Mode V K) (a : Sizes.State V) (x : V) (l : List V)
    (p : Option V) (i : V) (r : List V) :
    target D a x l p i r = seen (Sizes.target (rules D) a x l p i r) := by
  simp only [target,Sizes.target,back_eq]
  split
  · rfl
  cases a.slots (a.cells.name i) with
  | none => rfl
  | some v =>
    dsimp only
    cases v.onPath <;> rfl

theorem command_eq (D : Mode V K) (m : ℕ) (a : Sizes.State V) :
    command D m a = seen (Sizes.command (rules D) m a) := by
  simp only [command,Sizes.command,resume_eq,resolve_eq,target_eq]
  cases a.path with
  | nil => rfl
  | cons x l =>
    dsimp only
    cases a.slots (a.cells.name x) with
    | none => rfl
    | some v =>
      dsimp only
      cases v.pin.need <;> rfl

end

end
end FastLDMI.DNSClock
