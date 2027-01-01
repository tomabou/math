import FastLDMI.Window.Session.Seal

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

/-! # In-place deposits into the dense origin of a batch

A deposit is supported on two strips. A cell is charged exactly once
even in their intersection. The batch records are read-only and the
origin row is passed linearly to its next overwrite.
-/

def row (x y : V → K) : List V → Result (V → K)
  | [] => ⟨x,steps [.read,.jump,.write]⟩
  | j::l =>
    let q := row x y l
    ⟨Function.update q.value j (q.value j+y j),q.cost+
      steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.add,.write,.write]⟩

omit [Field K] in
theorem switch {A : Type} (y : V → A) (v : A) (i j : V) :
    Function.update y i v j = if j = i then v else y j := by
  by_cases h : j = i
  · subst j; simp
  simp [h]

theorem row_ok (x y : V → K) (w : u.Nodup) :
    ((row x y u).value = fun j => x j + if j ∈ u then y j else 0) ∧
    (row x y u).cost ≤ 3+13*u.length := by
  induction u with
  | nil => simp [row,steps]
  | cons i l ih =>
    obtain ⟨f,h⟩ := List.nodup_cons.mp w
    obtain ⟨z,e⟩ := ih h
    simp only [row,z,steps,List.length_nil,List.length_cons]
    refine ⟨?_,by omega⟩
    ext j
    rw [switch]
    by_cases w : j = i
    · subst j; simp [f]
    simp [w]

def cells (X Y : Matrix V V K) (cols : List V) :
    List V → Result (Matrix V V K)
  | [] => ⟨X,steps [.read,.jump,.write]⟩
  | i::l =>
    let q := cells X Y cols l
    let w := row (q.value i) (Y i) cols
    ⟨Matrix.of (Function.update q.value i w.value),
      q.cost+w.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.write,.write]⟩

theorem cells_ok (X Y : Matrix V V K) (p : r₀.Nodup) (q : u.Nodup) :
    let y := cells X Y r₀ u
    (∀ i j, y.value i j = X i j + if i ∈ u ∧ j ∈ r₀ then Y i j else 0) ∧
    y.cost ≤ 3+18*u.length+13*u.length*r₀.length := by
  induction u with
  | nil => simp [cells,steps]
  | cons i l ih =>
    obtain ⟨f,h⟩ := List.nodup_cons.mp q
    obtain ⟨z,e⟩ := ih h
    obtain ⟨a,b⟩ := row_ok ((cells X Y r₀ l).value i) (Y i) p
    simp only [cells,a,steps,List.length_nil,List.length_cons]
    refine ⟨?_,by rw [mul_add,mul_add,add_mul,mul_one];omega⟩
    intro j k
    rw [Matrix.of_apply,switch]
    by_cases w : j = i
    · subst j; simp [f,z]
    simp [w,z]

end Add
end Session

end
end FastLDMI.Gliding
