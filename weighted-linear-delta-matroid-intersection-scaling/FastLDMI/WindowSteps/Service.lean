import FastLDMI.Window.Convoy.Advance
import FastLDMI.Window.Ship.Task
import FastLDMI.Execution.Steps.Events

/-! The subroutines directly invoked from the six fixed control blocks. A call stores its actual operands. Its cost comes from the selected routine. The recursive child block is Cells.copyAll. The repair takes the capsule already stored in the packet. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}

inductive Call : Type → Type 1 where
  | vector {V U : Type} (v : Axis V) (a : V → U) : Call (V → U)
  | partners {V T I : Type} (v : Axis V) (e : V → Axes T I) (g : Axes T I → V) :
      Call (V → V)
  | owners {V : Type} (v : Axis V) : Call (V → Option V)
  | rows {V K : Type} [DecidableEq V] [Field K]
      (v : Axis V) (C : Finset V) (B : Matrix V V K) : Call (Matrix V V K)
  | cross {V K : Type} [DecidableEq V] [Field K]
      (v : Axis V) (C : Finset V) (m : V → V) (B : Matrix V V K) : Call (Matrix V V K)
  | children {V K : Type} [DecidableEq V] [Field K] (v : Axis V) (C : Finset V)
      (m : V → V) (k : ℕ) (a : V → Twig V K) : Call (V → Twig V K)
  | overlay {V U : Type} [DecidableEq V] (v : Axis V) (C : Finset V)
      (x y : V → U) : Call (V → U)
  | matrix {V K : Type} [DecidableEq V] [Field K] {k : ℕ}
      (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
      (g : V → Fin k) (C : Finset V) (x y : Matrix V V K) (c : Session.Capsule (Fin k) K) :
      Call (Matrix V V K)
  | forest {V K : Type} [DecidableEq V] [Field K] (v : Axis V) (C : Finset V)
      (x : Store V K) : Call (Store V K)
  | install {V K : Type} [Fintype V] [DecidableEq V] [Field K] (v : Axis V)
      (x : Store V K) : Call (Store V K)
  | tickets {V T I W : Type} [DecidableEq T] [DecidableEq W] [DecidableEq V]
      (v : Axis V) (e : V → Axes T I) (B : Numeric.Tree T W) (w : W)
      (t : Finset T) : Call (Finset V)
  | elements {V : Type} [DecidableEq V] (v : Axis V) : Call (Finset V)
  | warm {V K : Type} [DecidableEq V] (v : Axis V) (a : V → V)
      (s : Finset V) (y : Store V K) (u : ℤ) : Call (Store V K)
  | travel {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
      (v : Axis V) (β : MM.Bank) (p : V → V) (r : V → Option V)
      (F t : Finset V) (c u : ℤ) (x : Store V K) : Call (Epoch.Output V K)
  | estimate {T I W K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W]
      [Field K] [DecidableEq K] (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
      (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
      (t : Finset T) (F : Finset W) (q : W → Option ℕ) : Call (W → ℕ)
  | book {T I W K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W]
      [Field K] [DecidableEq K] (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
      (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
      (t : Finset T) (F : Finset W) (σ : W → ℕ) :
      Call (W → Option (Ship.Packet (Axes T I) K))
  | sequence {T I W K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W]
      [Field K] (v : Axis (Axes T I)) (x : Store (Axes T I) K) (F : Finset W)
      (j : W → Option (Ship.Packet (Axes T I) K)) (l : List W) :
      Call (Store (Axes T I) K)
  | doubled {V T W : Type} [DecidableEq W] (a : Axis W) (v : Axis V)
      (B : Numeric.Tree T W) (seed : T) (σ : W → ℕ) (D : MatrixD V W) :
      Call (MatrixD V W)

def Call.run : {A : Type} → Call A → MM.Result A
  | _, @Call.vector _V _U v f => Cells.vector v f
  | _, .partners v e g => Cells.vector v (g ∘ mate ∘ e)
  | _, .owners v => Cells.vector v (fun _ => none)
  | _, @Call.rows _V _K _eq _field v C B => Cells.rows v C B
  | _, @Call.cross _V _K _eq _field v C m B => Cells.cross v C m B
  | _, @Call.children _V _K _eq _field v C m k a => Cells.tree v C m (Cells.copyAll v k a)
  | _, @Call.overlay _V _U _eq v C x y => Tiles.overlay v C x y
  | _, @Call.matrix _V _K _eq _field _k v b h e g C x y c => Tiles.matrix v b h e g C x y c
  | _, @Call.forest _V _K _eq _field v C x => Cells.forest v C x
  | _, @Call.install _V _K _f _eq _field v x => Cells.install v x
  | _, @Call.tickets _V _T _I _W _d _e₁ _eq v e B w t => Ship.tickets v e B w t
  | _, @Call.elements _V _eq v => let s := Stations.elements v; ⟨s.val,s.time⟩
  | _, @Call.warm _V _K _eq v a s y u => Ship.warm v a s y u
  | _, @Call.travel _V _K _eq _field _d v β p r F t c u x => Epoch.travel v β p r F t c u x
  | _, @Call.estimate _T _I _W _K _t₀ _i₀ _w₀ _field _d a v β B D x t F q => Ship.estimate a v β B D x t F q
  | _, @Call.book _T _I _W _K _t₀ _i₀ _w₀ _field _d a v β B D x t F σ => Convoy.book a v β B D x t F σ
  | _, @Call.sequence _T _I _W _K _t₀ _i₀ _w₀ _field v x F j l => Convoy.seq v x F j l
  | _, @Call.doubled _V _T _W _w₀ a v B seed σ D =>
    let s := Global.Sweep.doubled a v B seed σ D
    ⟨s.val,s.time⟩

end
end FastLDMI.WindowSteps

/-! Time is read from the completed log. The continuation receives only its predecessor's result. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}

inductive Action : Type 1 where
  | step (e : Steps.Event)
  | sub {A : Type} (c : Call A)

def Action.cost : Action → ℕ
  | .step _ => 1
  | .sub c => c.run.cost

structure Trace (A : Type) where
  value : A
  log : List Action

variable {A B : Type}

def Trace.cost (p : Trace A) := (p.log.map Action.cost).sum
def measured (p : Trace A) : MM.Result A := ⟨p.value,p.cost⟩

scoped instance : Monad Trace where
  pure x := ⟨x,[]⟩
  bind p k :=
    let q := k p.value
    ⟨q.value,p.log ++ q.log⟩

theorem bind_value (p : Trace A) (k : A → Trace B) :
    (p >>= k).value = (k p.value).value := rfl

theorem bind_log (p : Trace A) (k : A → Trace B) :
    (p >>= k).log = p.log ++ (k p.value).log := rfl

theorem bind_cost (p : Trace A) (k : A → Trace B) :
    (p >>= k).cost = p.cost + (k p.value).cost := by
  simp only [Trace.cost,bind_log,List.map_append,List.sum_append]

theorem pure_value (a : A) : (pure a : Trace A).value = a := rfl
theorem pure_cost (a : A) : (pure a : Trace A).cost = 0 := rfl

def read (a : A) : Trace A := ⟨a,[.step .load]⟩
def put (a : A) : Trace A := ⟨a,[.step .store]⟩
def jump : Trace Unit := ⟨(),[.step .jump]⟩
def allocate : Trace Unit := ⟨(),[.step .allocate]⟩
def literal (a : A) : Trace A := ⟨a,[.step .literal]⟩

/-- Move a reference from a local slot to an outgoing slot. -/
def move (a : A) : Trace A := do
  let x ← read a
  put x

/-- Transfer a reference including the receiving read. -/
def pass (a : A) : Trace A := do
  let x ← move a
  read x

/-- Enter, run the specified routine, return, and store the returned reference. -/
def call (c : Call A) : Trace A := ⟨c.run.value,[.step .jump,.sub c,.step .jump,.step .store]⟩

theorem read_value (a : A) : (read a).value = a := rfl
theorem put_value (a : A) : (put a).value = a := rfl
theorem move_value (a : A) : (move a).value = a := rfl
theorem pass_value (a : A) : (pass a).value = a := rfl
theorem literal_value (a : A) : (literal a).value = a := rfl
theorem call_value (c : Call A) : (call c).value = c.run.value := rfl

theorem read_cost (a : A) : (read a).cost = 1 := rfl
theorem put_cost (a : A) : (put a).cost = 1 := rfl
theorem move_cost (a : A) : (move a).cost = 2 := rfl
theorem pass_cost (a : A) : (pass a).cost = 3 := rfl
theorem literal_cost (a : A) : (literal a).cost = 1 := rfl
theorem allocate_cost : allocate.cost = 1 := rfl
theorem jump_cost : jump.cost = 1 := rfl

theorem call_cost (c : Call A) : (call c).cost = c.run.cost + 3 := by
  change 1 + (c.run.cost + (1 + (1 + 0))) = _
  omega

theorem measured_eq {p : Trace A} {q : MM.Result A}
    (v : p.value = q.value) (t : p.cost = q.cost) : measured p = q := by
  rw [measured,v,t]

end
end FastLDMI.WindowSteps

/-! Projection of a log onto subroutine calls preserves actual operands and their order. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}

def Action.isCall : Action → Bool
  | .step _ => false
  | .sub _ => true

variable {A B : Type}

def calls (p : Trace A) : List Action := p.log.filter Action.isCall

theorem calls_bind (p : Trace A) (k : A → Trace B) :
    calls (p >>= k) = calls p ++ calls (k p.value) := by
  simp only [calls,bind_log,List.filter_append]

theorem calls_read (x : A) : calls (read x) = [] := rfl
theorem calls_put (x : A) : calls (put x) = [] := rfl
theorem calls_pass (x : A) : calls (pass x) = [] := rfl
theorem calls_move (x : A) : calls (move x) = [] := rfl
theorem calls_literal (x : A) : calls (literal x) = [] := rfl
theorem calls_pure (x : A) : calls (pure x : Trace A) = [] := rfl
theorem calls_jump : calls jump = [] := rfl
theorem calls_allocate : calls allocate = [] := rfl
theorem calls_one (c : Call A) : calls (call c) = [.sub c] := rfl

end
end FastLDMI.WindowSteps
