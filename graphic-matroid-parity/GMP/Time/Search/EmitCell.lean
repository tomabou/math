import GMP.Time.Search.Position

/-!
# Filling an incidence cell from its two compact addresses
-/

namespace GMP.Search.Geometry.Catalog

open GMP.Cost GMP.Queries.Digit GMP.Cluster GMP.Structures.Generation

abbrev Env := Store × ℕ × ℕ × ℕ
abbrev Input := ℕ × Pattern × TypeId

def callAnswer (z : (((Store × ℕ) × Four) × ℕ) × ℕ × Pattern × TypeId) :=
  answer z.1.1.1.1 z.2.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2.2.1 z.2.2.2

theorem callAnswer_expr : Expr Bit callAnswer := exprAnswer

def emit (x : Env × Input) : Run (Env × Cell) :=
  let s := x.1.1
  let env := x.1.2
  let d := env.2.1
  let i := x.2.1
  let y := x.2.2.1
  Cost.bind (Cost.frame openSlots ((env,x.2.2),(s,d,i),y.1)) fun z =>
  Cost.bind (Cost.frame unpackSlot ((z.1,z.2.2),z.2.1,z.1.2.2.1)) fun w =>
  Cost.bind (callAnswer ((((w.2.1.1,w.2.1.2.2),w.1.2),w.2.2),w.1.1.1.1,w.1.1.2)) fun u =>
  ret ((w.2.1.1,w.1.1.1),u)

def generate (z : Env × ℕ) : Run (Env × Cell) :=
  Cost.bind (firstIndex.coordinates (z.1.2.2.2,z.2)) fun x => emit (z.1,x)

theorem emit_checked : Checked Bit emit := by
  unfold emit
  certify_cost [openSlots_checked,unpackSlot_checked,callAnswer_expr]

theorem generate_checked : Checked Bit generate := by
  unfold generate
  certify_cost [firstIndex.coordinates_expr,emit_checked]

def output (s : Store) (N d : ℕ) (t : Input) := matrix s N d t.1 t.2.1 t.2.2

def cell (s : Store) (N d j : ℕ) := output s N d (firstIndex.coordinates (base d,j)).1

variable {s : Store} {N K H d i : ℕ} (L : Layout s N K H) (g : Incidence s N)
include L g

theorem emit_spec (hi : i ≤ K) (b d : ℕ) (y : Pattern) (k : TypeId) :
    let z := emit ((s,N,d,b),i,y,k)
    z.1 = ((s,N,d,b),matrix s N d i y k) ∧ z.2 ≤ 3069+140*d := by
  obtain ⟨r,rCost⟩ := openSlots_spec s i d y.1
  obtain ⟨c,cCost⟩ := unpackSlot_spec s i d k.1
  have := answer_price L g (child_small L hi d k.1) i (cuts s d i y.1) y k
  simp only [emit,Cost.bind,Cost.frame,ret,r,c,callAnswer,matrix]
  exact ⟨trivial,by omega⟩

theorem generate_spec (d : ℕ) :
    Calls generate (s,N,d,base d) (firstIndex.bound (base d,K+1)).1 (cell s N d)
      (3253+140*d) := by
  intro j hj
  let t := (firstIndex.coordinates (base d,j)).1
  have lt : t.1 ≤ K := Nat.le_of_lt_succ (firstIndex.coordinates_spec (base_pos d) hj).1
  obtain ⟨ok,price⟩ := emit_spec L g lt (base d) d t.2.1 t.2.2
  have decode := firstIndex.coordinates_le (base d) j
  rw [firstIndex_work] at decode
  simp only [generate,Cost.bind]
  exact ⟨ok,Nat.add_le_add_right (Nat.add_le_add decode price) 1 |>.trans (by omega)⟩

end GMP.Search.Geometry.Catalog

