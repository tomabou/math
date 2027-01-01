import FastLDMI.Window.Session.Cost

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Session
open Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable {t m₀ k₀ : ℕ} {z : List (List (Slot V K))}
variable {x y : Tray V K}
variable {s o : Live V K}
namespace Add
variable {R S : Finset V} {u r₀ : List V}

def put (s : Live V K) (X : Matrix V V K) : Live V K :=
  { s with tray := {s.tray with base := X} }

theorem table (s : Live V K) (c : Bool) (Y : Matrix V V K) :
    (put s (s.tray.base+Y)).table c = s.table c + Y := by
  ext i j
  simp only [put,Live.table,Tray.apply,Matrix.of_apply,Tray.total,Matrix.add_apply]
  ring

theorem put_good (q : Live.Good n b s) (X : Matrix V V K) :
    Live.Good n b (put s X) :=
  ⟨⟨q.query.wires,q.query.length,q.query.value⟩,q.logs,q.order,q.short,q.ticks⟩

def single (i j : V) : Matrix V V K :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

def one (s : Live V K) (i j : V) : Result (Live V K) :=
  let x := s.tray.base
  let u := Function.update (x i) j (x i j + 1)
  let w := Matrix.of (Function.update x i u)
  ⟨put s w,steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .add,.write,.write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩

theorem one_ok (s : Live V K) (i j : V) :
    (one s i j).value = put s (s.tray.base + single i j) ∧ (one s i j).cost ≤ 23 := by
  refine ⟨congrArg (put s) ?_,le_rfl⟩
  ext a b
  rw [Matrix.of_apply,switch,Matrix.add_apply,single,Matrix.of_apply]
  by_cases h : a = i <;> by_cases w : b=j <;> simp [h,w,switch]

def add (v : Axis V) (s : Live V K) (R S : Finset V) (Y : Matrix V V K) : Result (Live V K) :=
  let y := strips v R S s.tray.base Y
  ⟨put s y.value,y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write]⟩

theorem add_ok (v : Axis V) (s : Live V K) (h : S ⊆ R) (p : Rack.Frame R S Y) :
    (add v s R S Y).value = put s (s.tray.base + Y) ∧
      (add v s R S Y).cost ≤ 120*(v.len+1+R.card*S.card) := by
  obtain ⟨z,u⟩ := strips_ok (Y:=Y) v s.tray.base h p
  simp only [add,z,steps,List.length_cons,List.length_nil]
  rw [mul_assoc 26] at u
  exact ⟨trivial,by omega⟩

end Add
end Session

end
end FastLDMI.Gliding
