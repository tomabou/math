import NR53.AlarmExecute
import NR53.AlarmCompile
import NR53.AlarmWalk
import NR53.AlarmOutput
import NR53.AlarmAxes
import NR53.HeldRay

/-! One paid examination of all due contacts up to the first blocker. The path, the intermediate keys, the number of pops, and the stopping time are not given to the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}
variable {h₁ k₁ : I → ℕ} {P : I → Clocks} {K : I → Keys} {z : I → Banks} {D : I → ℤ} {f : I → Result}

def scanCost (k : ℕ) (b : ℝ) := ((k:ℝ)+1)*b

theorem Reader.program (y : Reader F x u R T) (l : Fixed F u)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i))
    (a : ∀ i, Both (u (x i)) (P i) (K i) (z i))
    (m : ∀ i, Room (u (x i)) (P i) (h₁ i)) (r : ∀ i, D i ≤ 2*(h₁ i:ℤ))
    (e : ∀ i, Walk (u (x i)) (R i) (z i) (D i) (f i) (k₁ i)) :
    Paid F (fun i => (x i,z i,D i)) f (fun i => scanCost (k₁ i) (T i)) := by
  obtain ⟨l₀,q,g,j,c₁,c₂,c₃,c₄,b⟩ := y.compile l s w
  have B : Budget (fun i => scanCost (k₁ i) (T i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (w i).one
  have v := Fixed.var (X:=Frame X) (F:=F)
  refine (v.pair (fixed_capacity (v.fst.seq l)) |>.paid (fun i => (x i,z i,D i)) B).seq ?_
  refine ⟨StackFold.code l₀ q g j,unitCharge c₁ c₂ c₃ c₄,fun i => ?_⟩
  have t := (e i).bound (a i) (m i) (r i) (s i)
  have c := (e i).exec (a i) (m i) (r i) (b i) t
  exact ⟨c.1,c.2.trans_eq (mul_assoc _ _ _)⟩

/-! One uniform program computes the stop, exact ordered output array and updated banks. The only entry-specific subprogram is the paid predicate for one selected contact. -/
theorem Reader.examine (y : Reader F x u R T) (l : Fixed F u)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i))
    (a : ∀ i, Both (u (x i)) (P i) (K i) (z i))
    (m : ∀ i, Room (u (x i)) (P i) (h₁ i)) (r : ∀ i, D i ≤ 2*(h₁ i:ℤ)) :
    ∃ (f : I → Result) (k : I → ℕ),
      (∀ i, Found (u (x i)) (P i) (K i) (z i) (R i) (D i) (f i) (k i)) ∧
      Paid F (fun i => (x i,z i,D i)) f (fun i => scanCost (k i) (T i)) := by
  choose f k e using fun i => (a i).run (m i) (r i) (R i)
  exact ⟨f,k,fun i => (e i).found (a i) (m i) (r i),y.program l s w a m r e⟩

/-! Connect the paid entry reader to the selection program. It performs the bounds checks before accessing a rectangle and treats an out-of-range padding cell as zero. -/
def blocks (u : Plan) (A : Grid F) (e : Addr) : Bool :=
  if row e < rows u ∧ col e < cols u then !(decide (A (row e) (col e) = 0)) else false

theorem blocks_iff {p : Plan} {A : Grid F} {e : Addr} :
    blocks p A e = true ↔ legal p e ∧ A (row e) (col e) ≠ 0 := by
  simp [blocks,legal_iff]

theorem fixed_row {e : X → Addr} (a : Fixed F e) :
    Fixed F (fun i => row (e i)) := a.fst.branch a.snd.snd a.snd.fst

theorem fixed_col {e : X → Addr} (a : Fixed F e) :
    Fixed F (fun i => col (e i)) := a.fst.branch a.snd.fst a.snd.snd

theorem valid_test {e : X → Addr} (p : Fixed F u) (a : Fixed F e) :
    Fixed F (fun i => decide (row (e i) < rows (u i) ∧ col (e i) < cols (u i))) := by
  apply (((fixed_row a).lt p.snd.fst.fst).both ((fixed_col a).lt p.snd.snd.fst)).congr
  intro i
  simp [rows,cols,sources,side]

theorem read_cells {A : I → Grid F} (p : Fixed F u)
    (y : Held.Cells x (fun i => rows (u (x i))) (fun i => cols (u (x i))) A T) :
    Reader F x u (fun i => blocks (u (x i)) (A i)) T := by
  let a (j : Request x u) := (x j.1,j.2.val)
  let b (j : Request x u) := T j.1
  let v (j : Request x u) := A j.1 (row j.2.val) (col j.2.val)
  have f := Fixed.var (X:=X × Addr) (F:=F)
  have r : Budget b := fun j => y.budget j.1
  have g := (valid_test (f.fst.seq p) f.snd).paid a r
  let good (j : Request x u) :=
    row j.2.val < rows (u (x j.1)) ∧ col j.2.val < cols (u (x j.1))
  let J := {j : Request x u // decide (good j) = true}
  have l : Paid F (fun j : J => a j.val) (fun j => v j.val) (fun j => b j.val) := by
    have c := y.pull (fun j : J => j.val.1)
    have t := c.advance (y:=fun j : J => a j.val) f.fst
    exact t.get (fixed_row f.snd) (fixed_col f.snd)
      (fun j => (of_decide_eq_true j.property).1)
      (fun j => (of_decide_eq_true j.property).2)
  have s := l.thenFixed Fixed.var.isZero.neg (fun j => r j.val)
  have e := Paid.choose (b:=fun j => !(decide (v j = 0))) (d:=fun _ => false)
    r g s ((Fixed.bit false).paid _ (fun j => r j.val))
  apply e.congr
  intro j
  change (if decide (good j) then !(decide (v j = 0)) else false) =
    (if good j then !(decide (v j = 0)) else false)
  simp

end NR53.Alarm
