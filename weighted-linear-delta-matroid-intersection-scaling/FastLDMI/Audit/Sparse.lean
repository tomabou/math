import FastLDMI.Audit.Scan

/-!
An explicit sparse representation of Coordinates.select. The caller
may supply arbitrary old contents for both address arrays. A valid
position is smaller than the cached length and names the queried key
in the reverse table. The output list and both tables are built in one
pass, with no clearing scan of the ambient set.
-/
open Matrix LDMI Finset
namespace FastLDMI.Audit.Sparse
open Arms Arms.Dag Arms.Coordinates
variable {V : Type} [DecidableEq V] {n : ℕ}

structure Buffer (V : Type) where
  stamp : V → ℕ
  back : ℕ → Option V

structure Entries (V : Type) where
  table : Buffer V
  rows : List V
  len : ℕ

def blank (z : Buffer V) : Entries V := ⟨z,[],0⟩

def push (e : Entries V) (x : V) : Entries V :=
  ⟨⟨Function.update e.table.stamp x e.len,
     Function.update e.table.back e.len (some x)⟩,x::e.rows,e.len+1⟩

def valid (e : Entries V) :=
  e.len = e.rows.length ∧ ∀ i, i < e.len → ∃ x, e.table.back i = some x

theorem push_valid {e : Entries V} (a : valid e) (x : V) : valid (push e x) := by
  refine ⟨by simp [push,a.1],?_⟩
  intro i h
  by_cases b : i = e.len
  · exact ⟨x,by simp [push,b]⟩
  change i < e.len+1 at h
  obtain ⟨y,p⟩ := a.2 i (by omega)
  exact ⟨y,(Function.update_of_ne b _ _).trans p⟩

def hit (e : Entries V) (x : V) : Measured Bool :=
  let j := e.table.stamp x
  if j < e.len then
    ⟨decide (e.table.back j = some x),steps [.read,.read,.jump,.read,.jump]⟩
  else ⟨false,steps [.read,.read,.jump,.read,.write]⟩

theorem hit_time (e : Entries V) (x : V) : (hit e x).time = 5 := by
  simp only [hit]
  split <;> rfl

theorem hit_iff (e : Entries V) (x : V) :
    (hit e x).result = true ↔ e.table.stamp x < e.len ∧
      e.table.back (e.table.stamp x) = some x := by
  simp only [hit]
  split <;> simp_all

theorem hit_push (e : Entries V) (x y : V) :
    (hit (push e x) y).result = true ↔ y = x ∨ (hit e y).result = true := by
  rw [hit_iff,hit_iff]
  by_cases b : y = x
  · simp [push,b]
  by_cases c : e.table.stamp y = e.len
  · simp [push,b,Ne.symm b,c]
  simp only [push,Function.update_of_ne b,Function.update_of_ne c,b,false_or]
  rw [show e.table.stamp y < e.len+1 ↔ e.table.stamp y < e.len by omega]

def fill (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool) :
    List (Fin n) → Measured (Entries V)
  | [] => ⟨blank z,steps [.read,.jump,.write]⟩
  | i :: l =>
    let y := fill z p t l
    if t i then
      ⟨push y.result (p i),y.time+steps [.read,.jump,.read,.read,.jump,.read,
        .read,.write,.write,.write,.write,.add,.write]⟩
    else ⟨y.result,y.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write]⟩

theorem fill_exact (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool) (l : List (Fin n)) :
    let r := fill z p t l
    let q := Coordinates.collect p t l
    valid r.result ∧ r.result.rows = q.result ∧ r.time = q.time ∧
      ∀ x, (hit r.result x).result = true ↔ x ∈ q.result := by
  induction l with
  | nil => simp [fill,Coordinates.collect,blank,valid,hit_iff]
  | cons i l ih =>
    obtain ⟨u,b,a,w⟩ := ih
    cases c : t i <;> simp only [fill,Coordinates.collect,c,if_false,if_true,
      Bool.false_eq_true,a]
    · exact ⟨u,b,trivial,w⟩
    refine ⟨push_valid u _,by simp [push,b],rfl,fun x => ?_⟩
    rw [hit_push,List.mem_cons,w]

def select (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool) :=
  let y := fill z p t (List.finRange n)
  (⟨y.result,y.time+steps [.read,.jump,.read,.write]⟩ : Measured (Entries V))

theorem select_exact (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool) :
    let r := select z p t
    let q := Coordinates.select p t
    valid r.result ∧ r.time = q.time ∧
      ∀ i, hit r.result i = ⟨decide (i ∈ q.result),5⟩ := by
  obtain ⟨u,_,a,w⟩ := fill_exact z p t (List.finRange n)
  refine ⟨u,congrArg (· + 4) a,fun i => congrArg₂ Measured.mk ?_ (hit_time _ _)⟩
  exact Bool.eq_iff_iff.mpr (by simp only [select,Coordinates.select,decide_eq_true_eq,List.mem_toFinset];exact w i)

theorem materialized (d : Axis V) (s : Finset V) (z : Buffer V)
    (t : Fin (order d s).length → Bool) :
    (select z (point d s) t).result.rows =
      order d (Coordinates.select (point d s) t).result :=
  (fill_exact z (point d s) t _).2.1.trans (select_order d s t)

variable {K : Type} [Field K] [DecidableEq K]

def test (B : Matrix V V K) (X : Site V K) (l : List V) (e : Entries V) (j : V) :=
  let b := hit e j
  let t := Scan.inner B X j l
  (⟨(!b.result) && t.result,b.time+t.time⟩ : Measured Bool)

theorem test_exact (B : Matrix V V K) (X : Site V K) (l : List V)
    (z : Buffer V) (p : Fin n → V) (t : Fin n → Bool)
    (h : X.zone = (Coordinates.select p t).result) (j : V) :
    test B X l (select z p t).result j = TJ.Seed.scan B X l j := by
  rw [← Scan.column_exact,Scan.column,test,(select_exact z p t).2.2 j,h]
  simp [steps]

end FastLDMI.Audit.Sparse
