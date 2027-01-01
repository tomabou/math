import FastLDMI.Arms.Coordinates.Pour
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Direct component names with bounded relabeling

A cell holds a cached length and a linked list of physical indices.
The explicit traversal in `move` both prepends a list and rewrites its
component names.  Matching lengths are maintained by a single addition.
-/

variable {A : Type}

/-- A sparse table on the supplied domain list. The initial function
models the unaccessed complement; initialization writes each listed slot. -/
def scatter (f : V → A) (g : V → Measured A) : List V → Measured (V → A)
  | [] => ⟨f,steps [.read,.jump,.write]⟩
  | i :: l =>
    let u := scatter f g l
    let z := g i
    ⟨Function.update u.result i z.result,u.time+z.time+
      steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.write,.write]⟩

theorem scatter_at (f : V → A) (g : V → Measured A) {l : List V} (e : i ∈ l) :
    (scatter f g l).result i = (g i).result := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases m : i = x
    · simp [scatter,m]
    rw [scatter]
    exact (Function.update_of_ne m _ _).trans (ih ((List.mem_cons.mp e).resolve_left m))

theorem scatter_base (f : V → A) (g : V → Measured A) {l : List V} (e : i ∉ l) :
    (scatter f g l).result i = f i := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at e
    rw [scatter]
    exact (Function.update_of_ne e.1 _ _).trans (ih e.2)

theorem scatter_time (f : V → A) (g : V → Measured A) (l : List V)
    (a : ∀ i ∈ l, (g i).time ≤ n) :
    (scatter f g l).time ≤ 3+(10+n)*l.length := by
  induction l with
  | nil => simp [scatter,steps]
  | cons i l ih =>
    have u := ih (fun x e => a x (List.mem_cons_of_mem _ e))
    have v := a i List.mem_cons_self
    simp only [scatter,steps,List.length_cons,List.length_nil,mul_add,mul_one]
    omega

structure Cells (V : Type) where
  name : V → V
  cell : V → List V

namespace Cells

variable {C : Cells V}

structure Ground (C : Cells V) (s : Finset V) : Prop where
  name_mem : ∀ i ∈ s, C.name i ∈ s
  fixed : ∀ i ∈ s, C.name (C.name i) = C.name i
  nodup : ∀ i, (C.cell i).Nodup
  mem : ∀ {i j}, i ∈ C.cell j ↔ i ∈ s ∧ C.name i = j

def base (l : List V) : Measured (Cells V) :=
  let r := scatter id (fun i => ⟨i,steps [.read,.write]⟩) l
  let u := scatter (fun _ => []) (fun i => ⟨[i],steps [.read,.write,.write,.write]⟩) l
  ⟨⟨r.result,u.result⟩,r.time+u.time+steps [.read,.jump,.read,.jump,.write,.write]⟩

theorem base_name (l : List V) : (base l).result.name = id := by
  funext i
  unfold base
  by_cases q : i ∈ l
  · exact scatter_at _ _ q
  exact scatter_base _ _ q

theorem base_cell (l : List V) (i : V) :
    (base l).result.cell i = if i ∈ l then [i] else [] := by
  unfold base
  split
  next q => exact scatter_at _ _ q
  next q => exact scatter_base _ _ q

theorem base_ground (l : List V) : Ground (base l).result l.toFinset := by
  constructor
  · simp [base_name]
  · simp [base_name]
  · intro i; rw [base_cell]; split <;> simp
  intro i j
  rw [base_name,base_cell]
  by_cases e : i = j
  · subst j; simp
  simp [e,show i ∉ (if j ∈ l then [j] else []) by split <;> simp [e]]

theorem base_time (l : List V) : (base l).time ≤ 12+26*l.length := by
  have r := scatter_time id (fun i => ⟨i,steps [.read,.write]⟩) l (n := 2) (by intros;exact le_rfl)
  have u := scatter_time (fun _ => []) (fun i => ⟨[i],steps [.read,.write,.write,.write]⟩) l
    (n := 4) (by intros;exact le_rfl)
  unfold base
  exact (Nat.add_le_add_right (Nat.add_le_add r u) 6).trans (by omega)

def move (j : V) (f : V → V) (l : List V) : List V → Measured ((V → V) × List V)
  | [] => ⟨(f,l),steps [.read,.jump,.read,.write,.write]⟩
  | i :: u =>
    let m := move j f l u
    ⟨(Function.update m.result.1 i j,i :: m.result.2),
     m.time + steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,.write,.write,.write]⟩

theorem move_name (j : V) (f : V → V) (l u : List V) (i : V) :
    (move j f l u).result.1 i = if i ∈ u then j else f i := by
  induction u with
  | nil => simp [move]
  | cons a u ih =>
    by_cases q : i = a <;> simp [move,q,ih]

theorem move_cell (j : V) (f : V → V) (l u : List V) :
    (move j f l u).result.2 = u ++ l := by
  induction u <;> simp [move, *]

theorem move_time (j : V) (f : V → V) (l u : List V) :
    (move j f l u).time = 5+12*u.length := by
  induction u <;> simp [move,steps, *]
  omega

/-- `j` is the surviving name. -/
def append (C : Cells V) (i j : V) : Measured (Cells V) :=
  let m := move j C.name (C.cell j) (C.cell i)
  ⟨⟨m.result.1,Function.update (Function.update C.cell i []) j m.result.2⟩,
    m.time+steps [.read,.read,.read,.read,.jump,.read,.read,.add,
      .write,.write,.write,.write,.write,.write,.write]⟩

def join (C : Cells V) (i j : V) := (C.append i j).result

theorem append_time (C : Cells V) (i j : V) :
    (C.append i j).time = 20+12*(C.cell i).length := by
  simp only [append,move_time,steps,List.length_cons,List.length_nil]
  omega

theorem cell_join (C : Cells V) (i j : V) :
    (C.join i j).cell j = C.cell i ++ C.cell j := by
  simp [join,append,move_cell]

theorem cell_lost (C : Cells V) (e : i ≠ j) :
    (C.join i j).cell i = [] := by
  simp [join,append,e]

theorem cell_away (C : Cells V) (pi : x ≠ i) (pj : x ≠ j) :
    (C.join i j).cell x = C.cell x := by
  simp [join,append,pi,pj]

theorem Ground.name_join (g : C.Ground s) (i j : V) (p : x ∈ s) :
    (C.join i j).name x = if C.name x = i then j else C.name x := by
  simp [join,append,move_name,g.mem,p]

end Cells

end FastLDMI.Arms.DNS
