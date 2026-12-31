import PITField
import PITRational

/-!
# Computing the two pass counts, grid length and scalar capacity

A fixed header computes both bounds on the number of passes, the grid
length and the capacity for the arithmetic over K(T). Its own work and
all intermediate counters are covered by the same time polynomial.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.PIT
open Algorithm

variable {s d : ℕ}

structure Startup where
  single : Header Dim
  search : Header.Triple Dim

def Startup.run (e : Startup) (m n : ℕ) :=
  let x : Dim := ⟨m,0,n,0⟩
  let a := e.single.run x
  let b := e.search.run x
  (a.follow b).follow (.tick (a.value,b.value))

def sizes (t : Config s d) (m n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := width t m n
  (count t.single n,count t.combined n,g,searchCost t m n g 0 g+g)

def Initializes (t : Config s d) (e : Startup) (T : Polynomial ℕ) :=
  ∀ m n, let z := e.run m n
         z.value = sizes t m n ∧ z.peak ≤ T.eval (m+n)

theorem plan (t : Config s d) :
    ∃ (e : Startup) (T B : Polynomial ℕ), Initializes t e T ∧
      (∀ m n, (e.run m n).steps + (fieldCost t m n + ratCost t m n 0) ≤ T.eval (m+n)) ∧
      ∀ m n H, 2*(H + ratCost t m n H)+3 ≤ B.eval (m+n+H) := by
  have hm := PBound.rows
  have hn := PBound.vars
  have hH := PBound.bits
  have grid := poly_width t hm hn
  have aux := poly_searchCost t hm hn grid (.const 0) grid
  obtain ⟨a,P,ha⟩ := WS.pbound_count t.single hn
  obtain ⟨b,Q,hb⟩ := (WS.pbound_count t.combined hn).pack grid (aux.add grid)
  obtain ⟨T,time⟩ := ((poly_fieldCost t hm hn).add (poly_ratCost t hm hn (.const 0))).bound
  have prec := hH.add (poly_ratCost t hm hn hH)
  obtain ⟨B,bits⟩ := (((PBound.const 2).mul prec).add (.const 3)).bound
  refine ⟨⟨a,b⟩,P+Q+Polynomial.C 1+T,B,?_,?_,fun m n H => bits ⟨m,0,n,H⟩⟩
  · intro m n
    let x : Dim := ⟨m,0,n,0⟩
    obtain ⟨av,ab⟩ := ha x
    obtain ⟨bv,bb⟩ := hb x
    constructor
    · change ((a.run x).value,(b.run x).value) = _
      rw [av,bv]
      rfl
    · change max (max (a.run x).peak (b.run x).peak) 0 ≤ _
      change _ + _ ≤ P.eval (m+n) at ab
      change _ + _ ≤ Q.eval (m+n) at bb
      simp only [Polynomial.eval_add,Polynomial.eval_C]
      omega
  · intro m n
    let x : Dim := ⟨m,0,n,0⟩
    have ab : (a.run x).steps + (a.run x).peak ≤ P.eval (m+n) := (ha x).2
    have bb : (b.run x).steps + (b.run x).peak ≤ Q.eval (m+n) := (hb x).2
    have h : (a.run x).steps + (b.run x).steps + 1 ≤ P.eval (m+n) + Q.eval (m+n) + 1 := by
      omega
    simp only [Polynomial.eval_add,Polynomial.eval_C]
    exact Nat.add_le_add h (time x)

end BoundedRank.PIT
