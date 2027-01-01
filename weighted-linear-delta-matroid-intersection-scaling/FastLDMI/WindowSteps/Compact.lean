import FastLDMI.WindowSteps.Attach
import FastLDMI.WindowSteps.Batch

/-! One descending site update. A failed membership test bypasses the packet array. An absent packet leaves the running table intact. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K]

abbrev Jobs (T I K W : Type) := W → Option (Ship.Packet (Axes T I) K)
abbrev Table (T I K : Type) := Store (Axes T I) K

def choose (F : Finset W) (j : Jobs T I K W) (w : W) :
    Trace (Option (Ship.Packet (Axes T I) K)) :=
  let v := if w ∈ F then read (j w) else literal none
  ⟨v.value,[.step .fetch,.step .branch] ++ v.log ++ [.step .tag,.step .branch]⟩

omit [DecidableEq T] [DecidableEq I] [Field K] in
theorem choose_eq (F : Finset W) (j : Jobs T I K W) (w : W) :
    (choose F j w).value = (if w ∈ F then j w else none) ∧ (choose F j w).cost = 5 := by
  by_cases h : w ∈ F <;> simp only [choose,h,↓reduceIte] <;> exact ⟨rfl,rfl⟩

def applyOne (v : Axis (Axes T I)) (x : Table T I K) :
    Option (Ship.Packet (Axes T I) K) → Trace (Table T I K)
  | none => do
    let p ← move x
    jump
    pure p
  | some o => do
    let p ← read o
    let i ← move (axis v)
    let s ← move p.area
    let q ← move p
    let z ← move x
    jump
    let y ← attachTo i.get s q z
    jump
    pure y

def visit (v : Axis (Axes T I)) (F : Finset W) (j : Jobs T I K W)
    (w : W) (x : Table T I K) : Trace (Table T I K) := do
  let p ← choose F j w
  applyOne v x p

def update (v : Axis (Axes T I)) (F : Finset W) (j : Jobs T I K W)
    (w : W) (x : Table T I K) : MM.Result (Table T I K) :=
  match (if w ∈ F then j w else none) with
  | none => ⟨x,12⟩
  | some o =>
    let r := Tiles.attach v o x
    ⟨r.value,r.cost+20⟩

theorem visit_eq (v : Axis (Axes T I)) (F : Finset W) (j : Jobs T I K W)
    (w : W) (x : Table T I K) :
    let y := visit v F j w x
    let z := update v F j w x
    y.value = z.value ∧ 4 + y.cost = z.cost := by
  simp only [visit,bind_value,bind_cost,(choose_eq ..).1,(choose_eq ..).2,update]
  cases (if w ∈ F then j w else none) with
  | none => exact ⟨rfl,rfl⟩
  | some p =>
    simp only [Tiles.attach,← attach_eq]
    refine ⟨rfl,?_⟩
    simp only [applyOne,measured,bind_cost,read_value,read_cost,move_value,
      move_cost,jump_cost,pure_cost,Handle.get]
    omega

end
end FastLDMI.WindowSteps

/-! The original right-to-left order is postorder on the input list. The append law identifies the first processed site without materializing a reversal. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K]

def chain {A B : Type} (p : MM.Result A) (k : A → MM.Result B) : MM.Result B :=
  let q := k p.value
  ⟨q.value,p.cost + q.cost⟩

theorem chain_assoc {A B C : Type} (p : MM.Result A) (k : A → MM.Result B)
    (g : B → MM.Result C) :
    chain (chain p k) g = chain p (fun x => chain (k x) g) := by
  simp only [chain,Nat.add_assoc]

theorem seq_cons (v : Axis (Axes T I)) (F : Finset W) (j : Jobs T I K W)
    (x : Table T I K) (w : W) (l : List W) :
    Convoy.seq v x F j (w::l) = chain (Convoy.seq v x F j l) (update v F j w) := by
  rw [Convoy.seq]
  simp only [chain,update]
  cases (if w ∈ F then j w else none) with
  | none => rfl
  | some p =>
    apply congrArg₂ MM.Result.mk
    · rfl
    exact Nat.add_assoc _ _ _

theorem seq_last (v : Axis (Axes T I)) (F : Finset W) (j : Jobs T I K W)
    (x : Table T I K) (w : W) (l : List W) :
    Convoy.seq v x F j (l ++ [w]) =
      chain (update v F j w x) (fun u => Convoy.seq v u F j l) := by
  induction l with
  | nil =>
    rw [List.nil_append,seq_cons,Convoy.seq]
    simp only [chain,Convoy.seq]
    apply congrArg₂ MM.Result.mk
    · rfl
    exact Nat.add_comm _ _
  | cons p l ih =>
    rw [List.cons_append,seq_cons,ih,chain_assoc]
    simp only [seq_cons]

end
end FastLDMI.WindowSteps

/-! The concrete site axis uses a decreasing counter. There is no list construction, length scan or call on an out-of-bounds site. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K]

variable {n : ℕ}

theorem measured_bind {A B : Type} (p : Trace A) (k : A → Trace B) :
    measured (p >>= k) = chain (measured p) (fun y => measured (k y)) := by
  rw [measured,bind_cost]
  rfl

def position (k : ℕ) (h : k+1 ≤ n) : Trace (Fin n) :=
  ⟨⟨(k+1)-1,h⟩,[.step .load,.step .compare,.step .branch,.step .arithmetic]⟩

def slot (v : Axis (Axes T I)) (F : Finset (Fin n)) (j : Jobs T I K (Fin n))
    (k : ℕ) (h : k+1 ≤ n) (x : Table T I K) : Trace (Table T I K) := do
  let w ← position k h
  visit v F j w x

theorem slot_eq (v : Axis (Axes T I)) (F : Finset (Fin n)) (j : Jobs T I K (Fin n))
    (k : ℕ) (h : k+1 ≤ n) (x : Table T I K) :
    measured (slot v F j k h x) = update v F j ⟨k,h⟩ x := by
  have p := visit_eq v F j ⟨k,h⟩ x
  apply measured_eq
  · exact p.1
  rw [slot,bind_cost]
  exact p.2

def down (v : Axis (Axes T I)) (F : Finset (Fin n)) (j : Jobs T I K (Fin n)) :
    (k : ℕ) → k ≤ n → Table T I K → Trace (Table T I K)
  | 0,_,x => ⟨x,[.step .load,.step .compare,.step .branch]⟩
  | k+1,h,x => do
    let y ← slot v F j k h x
    down v F j k (Nat.le_of_succ_le h) y

theorem down_eq (v : Axis (Axes T I)) (F : Finset (Fin n)) (j : Jobs T I K (Fin n))
    (k : ℕ) (h : k ≤ n) (x : Table T I K) :
    measured (down v F j k h x) =
      Convoy.seq v x F j ((List.finRange k).map (Fin.castLE h)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [down,measured_bind,slot_eq,List.finRange_succ_last,
      List.map_append,List.map_map,List.map_singleton,seq_last]
    simp only [ih]
    rfl

theorem axis_eq (v : Axis (Axes T I)) (F : Finset (Fin n)) (j : Jobs T I K (Fin n))
    (x : Table T I K) (c : Coefficients) :
    measured (down v F j n le_rfl x) = Convoy.seq v x F j (Axis.fin n c).indices := by
  rw [down_eq]
  change Convoy.seq v x F j _ = Convoy.seq v x F j (List.finRange n)
  simp

end
end FastLDMI.WindowSteps

/-! Substitute the descending loop at the call made on a finite site axis. An index vector passed as a handle is replaced by its one-word width. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I] [Field K]
  {n : ℕ} {c : Coefficients} {v : Axis (Axes T I)}

def width (n : ℕ) : Trace {m : ℕ // m = n} := read ⟨n,rfl⟩

def compact (e : Args (.fin n c) v K ℕ) (r : Jobs T I K (Fin n)) :
    Trace (Table T I K) := do
  let h ← width n
  let i ← move e.rows
  let x ← move e.table
  let F ← move e.chosen
  let b ← move r
  let t ← move h
  jump
  let y ← down i.get F b t.val t.property.le x
  jump
  put y

theorem compact_eq (e : Args (.fin n c) v K ℕ) (r : Jobs T I K (Fin n)) :
    measured (compact e r) = measured (sequence e r) := by
  have q := axis_eq v e.chosen r e.table c
  apply measured_eq
  · simp only [compact,sequence,bind_value,move_value,width,read_value,put_value,
      Handle.get]
    exact congrArg MM.Result.value q
  simp only [compact,sequence,measured,bind_cost,move_cost,move_value,width,read_cost,
    read_value,put_cost,jump_cost,call_cost,Call.run,Handle.get]
  have d := congrArg MM.Result.cost q
  simp only [measured] at d
  rw [d]
  omega

variable [DecidableEq K]

def onFin (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K (Fin n) ℕ) : Trace (Global.Moved T I K (Fin n)) := do
  let e ← setup (.fin n c) v β x
  let b ← book e
  let r ← compact e b
  let d ← sweep e seed
  finish r d

theorem onFin_eq (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K (Fin n) ℕ) :
    measured (onFin n c v seed β x) = Convoy.perform (.fin n c) v seed β x := by
  rw [← perform_eq]
  simp only [onFin,perform,measured_bind,compact_eq]

theorem advance_fin (n : ℕ) (c : Coefficients) (v : Axis (Axes T I)) (seed : T)
    (β : MM.Bank) (x : Request T I K (Fin n) ℕ) (y : Global.Moved T I K (Fin n)) (t : ℕ) :
    Convoy.advance (.fin n c) v seed β x y t ↔
      (invoke (onFin n c v seed β x)).value = y ∧
        (invoke (onFin n c v seed β x)).cost = t := by
  rw [Convoy.advance,Stations.task,← onFin_eq,(invoke_eq ..).1,(invoke_eq ..).2]

end
end FastLDMI.WindowSteps
