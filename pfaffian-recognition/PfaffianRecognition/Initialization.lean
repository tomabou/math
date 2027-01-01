import PfaffianRecognition.Program

/-!
# Uniform initialization

A single fixed header computes the two pass bounds from the common
center theorem, the length of the grid, and the buffer capacity. Both
its running time and all its intermediate numbers are counted.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank Cost

structure Startup where
  base : Header Dim
  rest : Header.Triple Dim

def Startup.run (e : Startup) (n m : ℕ) : Outcome (ℕ × ℕ × ℕ × ℕ) :=
  let x : Dim := ⟨n,0,m,0⟩
  let a := e.base.run x
  let b := e.rest.run x
  (a.follow b).follow (.tick (a.value,b.value))

def dimensions (t : Plan) (n m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (count t.base m,count t.system m,width t m,capacity t n m (width t m))

def Initializes (t : Plan) (e : Startup) : Prop :=
  ∀ n m, (e.run n m).value = dimensions t n m

/-- A common bound including the input name size, initialization,
the height of all header counters and the total program work. -/
def Budgeted (t : Plan) (e : Startup) (T : Polynomial ℕ) : Prop :=
  ∀ n m, (e.run n m).steps + (e.run n m).peak + n + programCost t n m ≤ T.eval (n+m)

theorem initialization (t : Plan) :
    ∃ (e : Startup) (T : Polynomial ℕ), Initializes t e ∧ Budgeted t e T := by
  have hn := PBound.rows
  have hm := PBound.vars
  have grid := poly_width t hm
  have size := (poly_answer t hn hm grid grid).add grid
  obtain ⟨a,P,ha⟩ := WS.pbound_count t.base hm
  obtain ⟨b,Q,hb⟩ := (WS.pbound_count t.system hm).pack grid size
  obtain ⟨R,time⟩ := (hn.add (poly_program t hn hm)).bound
  refine ⟨⟨a,b⟩,P+Q+Polynomial.C 1+R,?_,?_⟩
  · intro n m
    let x : Dim := ⟨n,0,m,0⟩
    change ((a.run x).value,(b.run x).value) = _
    rw [(ha x).1,(hb x).1]
    rfl
  · intro n m
    let x : Dim := ⟨n,0,m,0⟩
    have u : (a.run x).steps + (a.run x).peak ≤ P.eval (n+m) := (ha x).2
    have v : (b.run x).steps + (b.run x).peak ≤ Q.eval (n+m) := (hb x).2
    have w : n + programCost t n m ≤ R.eval (n+m) := time x
    change (a.run x).steps+(b.run x).steps+1+max (max (a.run x).peak (b.run x).peak) 0 +
      n + programCost t n m ≤ _
    simp only [Polynomial.eval_add,Polynomial.eval_C]
    omega

end Pfaffian
