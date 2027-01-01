import FastLDMI.Arms.TF.Assemble

/-!
Expand the balanced engine's two list passes and final scatter. In the
implementation a child result can be reversed directly onto the tail.
The buffer for a packed row is filled one address at a time. No cell
lookup traverses a list.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable {A : Type}

def prepend (ys : List A) : List A → Measured (List A)
  | [] => ⟨ys,steps [.read,.jump,.read,.write]⟩
  | x::xs =>
    let p := prepend (x::ys) xs
    ⟨p.result,p.time+steps [.read,.jump,.read,.write,.jump,.read,.jump,.read,.write,.jump]⟩

theorem prepend_exact (ys xs : List A) :
    prepend ys xs = ⟨xs.reverse++ys,emitCost xs+emitCost xs⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [prepend,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,emitCost,
      steps,List.length_cons,List.length_nil]
    congr 1
    omega

def loadRows (r : V → K) : List (Entry V K) → Measured (List K)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | e::U =>
    let x := e.api.eval r
    let z := loadRows r U
    let t := prepend z.result x.result
    ⟨r e.pivot :: t.result,steps [.read,.jump,.read,.read,.read,.jump,.jump,.read,
      .read,.write,.jump,.jump]+x.time+z.time+t.time⟩

omit [DecidableEq V] [Field K] in
theorem load_exact (r : V → K) (U : List (Entry V K)) :
    loadRows r U = TF.load r U := by
  induction U with
  | nil => rfl
  | cons e U ih =>
    rw [loadRows,ih,prepend_exact,TF.load]
    simp only [Nat.add_assoc,List.cons_append]

def store : ℕ → List A → Measured (ℕ → Option A)
  | _,[] => ⟨fun _ => none,steps [.read,.jump]⟩
  | i,x::xs =>
    let t := store (i+1) xs
    ⟨Function.update t.result i (some x),steps [.read,.jump,.read,.write,.add]+t.time⟩

theorem store_at (i j : ℕ) (xs : List A) :
    (store i xs).result (i+j) = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [store]
  | cons x xs ih =>
    cases j with
    | zero => simp [store]
    | succ j =>
      rw [store]
      dsimp only
      rw [Function.update_of_ne (by omega),show i + j.succ = i+1+j by omega,ih]
      rfl

theorem store_time (i : ℕ) (xs : List A) :
    (store i xs).time = emitCost xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [store,emitCost]
    dsimp only
    rw [ih]
    rfl

def fillRows (n : ℕ) (U : List (Entry V K)) (r : V → K) : Measured (Fin n → K) :=
  let x := loadRows r U
  let t := store 0 x.result
  ⟨fun i => (t.result i.val).getD 0,steps [.read,.jump,.write]+x.time+t.time⟩

omit [DecidableEq V] in
theorem fill_exact (n : ℕ) (U : List (Entry V K)) (r : V → K) :
    fillRows n U r = TF.fill n U r := by
  unfold fillRows TF.fill
  rw [load_exact]
  dsimp only
  rw [store_time]
  congr 1
  funext i
  have p := store_at 0 i.val (TF.load r U).result
  rw [zero_add] at p
  rw [p]
  rfl

end FastLDMI.Audit.Sites
