import FastLDMI.ClosedCapsule.Program
import FastLDMI.Execution.Steps.Events

/-! Replace the returned action of a discharged session by the two links of a new tape head. Its tail and the slot lists remain shared. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

/-- Only used in statements identifying the old interface and result. -/
def interpret {A B : Type} (f : A → B) (p : MM.Result A) : MM.Result B :=
  ⟨f p.value,p.cost⟩

def headLink (s : Session.Live V K) : Steps.Evaluation (Tape V K) :=
  let a := s.tray
  let head := a.tape
  let tail := s.log
  ⟨head::tail,[.load,.load,.load,.allocate,.store,.store]⟩

omit [DecidableEq V] [Field K] in
theorem headLink_eq (s : Session.Live V K) :
    (headLink s).Emits (s.tray.tape::s.log) 6 := ⟨rfl,rfl⟩

def discharge (mode : Bool) (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (s : Session.Live V K) : MM.Result (Matrix V V K × Tape V K) :=
  let y := Queue.Tray.finish v β h mode s.tray
  let a := headLink s
  ⟨(y.value,a.value),y.cost + (a.events.length + 14)⟩

theorem discharge_eq (mode : Bool) (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (s : Session.Live V K) :
    interpret (fun y => (y.1,Session.action v β h y.2)) (discharge mode v β h s) =
      Session.discharge mode v β h s := rfl

structure Stopped (V K : Type) where
  main : Matrix V V K
  forms : Matrix V V K
  tape : Tape V K

def stop (v : Axis V) (β : MM.Bank) (h : 0 < b) (s : Spool.Twin V K) :
    MM.Result (Stopped V K) :=
  let a := discharge true v β h s.contact
  let x := discharge false v β h s.echo
  ⟨⟨a.value.1,x.value.1,a.value.2⟩,a.cost+x.cost+25⟩

theorem stop_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (s : Spool.Twin V K) :
    interpret (fun y => Spool.Twin.Output.mk y.main y.forms (Session.action v β h y.tape))
      (stop v β h s) = Spool.Twin.stop v β h s := rfl

end
end FastLDMI.ClosedCapsule

/-! A layer runner carries only an optional tape. Falling through an unexpected shape leaves the identity tag. All recursive continuations are supplied by build. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}
variable [DecidableEq K]

structure Out (V K : Type) where
  board : Stride.Board V K
  order : List V
  first : Lead V K

abbrev Runner (V K : Type) := Stride.Board V K → List V → MM.Result (Out V K)

def out (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Out V K) : Layering.Out V K :=
  ⟨a.board,a.order,lead v β h a.first⟩

def observe (v : Axis V) (β : MM.Bank) (h : 0 < b) (r : Runner V K) :
    Layering.Runner V K :=
  fun t refs => interpret (out v β h) (r t refs)

def bottom (v : Axis V) (β : MM.Bank) (h : 0 < b) : Runner V K :=
  fun t _ =>
  let y := stop v β h t.stream
  let j := Spool.Twin.start v y.value.main y.value.forms
  ⟨⟨⟨t.info,j.value⟩,v.indices,.replay y.value.tape⟩,y.cost+j.cost+34⟩

def switch (v : Axis V) (β : MM.Bank) (h : 0 < b) (next : Runner V K) : Runner V K :=
  fun t refs =>
  let y := Layering.shift v β h t
  let z := next y.value refs
  ⟨z.value,y.cost+z.cost+15⟩

def descend (v : Axis V) (next : Runner V K) (t : Stride.Board V K)
    (i r : V) (l : ℤ) (f : V → K) (a : Store V K) (refs : List V) : MM.Result (Out V K) :=
  let y := Stride.fall v t i r l f a
  let z := next y.value.1 refs
  let w := Stride.rejoin v z.value.board z.value.order y.value.2
  ⟨⟨w.value.1,w.value.2,z.value.first⟩,y.cost+z.cost+w.cost+60⟩

def walk (v : Axis V) (β : MM.Bank) (h : 0 < b) (next : Runner V K) :
    List V → Runner V K
  | [] => switch v β h next
  | i::tail => fun t refs =>
    match refs,t.info.nodes i with
    | r::rs,.fork l f a c => descend v (walk v β h next tail) t i r l f ⟨a,c⟩ rs
    | _,_ => ⟨⟨t,v.indices,.pass⟩,17⟩

theorem walk_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (next : Runner V K)
    (l : List V) :
    observe v β h (walk v β h next l) = Layering.walk v β h (observe v β h next) l := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    rw [walk,Layering.walk,← ih]
    funext t refs
    dsimp only [observe]
    cases refs <;> cases e : t.info.nodes i <;> rfl

def layer (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) (next : Runner V K) : Runner V K :=
  fun t refs =>
  let o := Layering.schedule v owner t.info E
  let w := walk v β h next o.value t refs
  let s := Layering.shift v β h w.value.board
  ⟨⟨s.value,w.value.order,w.value.first⟩,o.cost+w.cost+s.cost+49⟩

theorem layer_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) (next : Runner V K) :
    observe v β h (layer v β h owner E next) =
      Layering.layer v β h owner E (observe v β h next) := by
  funext t refs
  rw [Layering.layer,← walk_eq]
  rfl

def build (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) : ℕ → Runner V K
  | 0 => bottom v β h
  | d+1 => layer v β h owner E (build v β h owner E d)

theorem build_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) (d : ℕ) :
    observe (K:=K) v β h (build v β h owner E d) = Layering.run v β h owner E d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [build,Layering.run,layer_eq,ih]

end
end FastLDMI.ClosedCapsule

/-! Two references replace the combination created when returning from a layer walk. Only the newly allocated descriptor is written. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}
variable [DecidableEq K]

structure View (V K : Type) where
  tree : Store V K
  raw : Matrix V V K
  order : List V
  code : Orient V K

def view (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : View V K) : Layering.View V K :=
  ⟨a.tree,a.raw,a.order,orient v β h a.code⟩

def packSide (a : Lead V K) (s : Tape V K) : Steps.Evaluation (Orient V K) :=
  ⟨⟨a,s⟩,[.load,.load,.allocate,.store,.store]⟩

def dispatch (v : Axis V) (β : MM.Bank) (h : 0 < b) (u : Out V K) :
    MM.Result (View V K) :=
  let y := stop v β h u.board.stream
  let z := Layering.Tables.external v u.board.info.m y.value.main
  let a := packSide u.first y.value.tape
  ⟨⟨u.board.info.atB z.val,y.value.main,u.order,a.value⟩,
    y.cost+z.time+(35+a.events.length)⟩

omit [DecidableEq K] in
theorem dispatch_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (u : Out V K) :
    interpret (view v β h) (dispatch v β h u) =
      Layering.dispatch v β h (out v β h u) := rfl

def direction (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) (d : ℕ) (x : Store V K) : MM.Result (View V K) :=
  let y := Layering.load v x
  let w := build v β h owner E d y.value v.indices
  let z := dispatch v β h w.value
  ⟨z.value,y.cost+w.cost+z.cost+40⟩

theorem direction_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (E : Finset V) (d : ℕ) (x : Store V K) :
    interpret (view v β h) (direction v β h owner E d x) =
      Layering.orient v β h owner E d x := by
  rw [Layering.orient,← build_eq]
  rfl

end
end FastLDMI.ClosedCapsule
