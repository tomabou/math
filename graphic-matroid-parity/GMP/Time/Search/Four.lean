import GMP.Time.Search.Readout
import GMP.Time.Search.Chart
import GMP.Time.Table
import GMP.Structures.Auto

/-!
# Contact oracle for two physical units

Every lookup is a program using two code reads and four calls to the
initial interval oracle. The only dummy unit has index zero. Codes
for fresh and unused names are initialized by scalar tabulation.
-/

namespace GMP.Search.Probe

open GMP.Cost GMP.Graphic UMP UMP.HI.Reverse Ordered.Input Names

abbrev Codes := Array Pair
abbrev Witness := Rows × Codes

def contact : Rows × Pair × Pair → Run Bit :=
  combine fadd
    (combine fadd (fun z => probe (z.1,z.2.1.1,z.2.2.1))
      (fun z => probe (z.1,z.2.1.1,z.2.2.2)))
    (combine fadd (fun z => probe (z.1,z.2.1.2,z.2.2.1))
      (fun z => probe (z.1,z.2.1.2,z.2.2.2)))

theorem contact_checked : Expr Bit contact := by
  apply Expr.combine .add <;> apply Expr.combine .add <;> certify_cost [probe_checked]

theorem contact_cost (a : Rows) (u v : Pair) : (contact (a,u,v)).2 ≤ 160 := by
  unfold contact
  exact combine_add_le (a := 78) (b := 78)
    (combine_add_le (a := 37) (b := 37) (probe_cost _ _ _) (probe_cost _ _ _))
    (combine_add_le (a := 37) (b := 37) (probe_cost _ _ _) (probe_cost _ _ _))

def lookup (z : Witness × Pair) : Run Bit :=
  Cost.bind (Cost.read z.1.2 z.2.1 (0,0)) fun u =>
  Cost.bind (Cost.read z.1.2 z.2.2 (0,0)) fun v =>
  contact (z.1.1,u,v)

theorem lookup_checked : Expr Bit lookup := by certify_cost [contact_checked]

def code (p : Codes) (i : ℕ) : Pair := p[i]?.getD (0,0)

theorem lookup_cost (a : Rows) (p : Codes) (i j : ℕ) :
    (lookup ((a,p),i,j)).2 ≤ 164 := by
  change 1+(1+(contact (a,code p i,code p j)).2+1)+1 ≤ 164
  have := contact_cost a (code p i) (code p j)
  omega

def create (N : ℕ) : Run Codes := Cost.table
  (fun z : Unit × ℕ => ret (z.2,0)) (0,0) ((),N)

theorem create_checked : Checked Bit create :=
  Checked.input (p := fun n : ℕ => ((),n)) (q := Cost.table (fun z : Unit × ℕ => ret (z.2,0)) (0,0)) (.take (.pair .unit .index) (.pair (.lit .unit ()) .arg))
    (table_checked .unit pair_scalar
      (.value (.take pair_scalar (.pair (.snd .arg) (.lit .index 0)))) _)

@[simp] theorem create_size (N : ℕ) : (create N).1.size = N :=
  table_size _ _ _ _

theorem create_cost (N : ℕ) : (create N).2 = 3 + 7*N := by
  simp [create,table_cost,ret]

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {a : Rows} (T : Tree.Chart G s a) (hs : Independent G.matrix s)

def symbol (x : Option (Node n m)) : ℕ := (x.map num).getD 0

def encode (u : Physical.Code (Node n m)) := (symbol u.1,symbol u.2)

include T hs in
theorem symbol_val (x y : Option (Node n m)) :
    (probe (a,symbol x,symbol y)).1 =
      Physical.probe (chartAt G.matrix s (2*m+n)) x y := by
  cases x <;> cases y <;>
    simp [symbol,T.null,Physical.probe,Intervals.chart_bit T hs]

include T hs in
theorem contact_val (u v : Physical.Code (Node n m)) :
    (contact (a,encode u,encode v)).1 =
      Physical.value (chartAt G.matrix s (2*m+n)) u v := by
  simp only [contact,combine_val,fadd,encode,symbol_val T hs,Physical.value]

structure Stores (p : Codes) (u : Node n m → Physical.Code (Node n m)) : Prop where
  size : p.size = Tree.capacity n m
  reads : ∀ x, code p (num x) = encode (u x)

theorem create_stores (n m : ℕ) :
    Stores (n := n) (m := m) (create (Tree.capacity n m)).1 Physical.unit where
  size := create_size _
  reads x := by
    unfold create code
    rw [(table_spec _ _ _ _).2.2 (num x) (bound x)]
    rfl

variable {p : Codes} {u : Node n m → Physical.Code (Node n m)}

include T hs in
theorem lookup_val (h : Stores p u) (x y : Node n m) :
    (lookup ((a,p),num x,num y)).1 =
      Physical.value (chartAt G.matrix s (2*m+n)) (u x) (u y) := by
  change (contact (a,code p (num x),code p (num y))).1 = _
  rw [h.reads,h.reads,contact_val T hs]

include T hs in
theorem lookup_correct {t : UMP.HI.State (Node n m) Bit} (h : Stores p u)
    (hc : Physical.Chart (config G.matrix s) (chartAt G.matrix s (2*m+n)) t u)
    {x y : Node n m} (hxy : t.block x ≠ t.block y) :
    (lookup ((a,p),num x,num y)).1 = Physical.bit t.A x y := by
  rw [lookup_val T hs h,hc.sound hxy]

end GMP.Search.Probe

