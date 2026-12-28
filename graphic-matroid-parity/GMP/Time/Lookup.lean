import GMP.Time.ChunkMath
import Mathlib.Data.Nat.Log

/-!
# Constructing and querying the short-index table

The preprocessing input is just the block length b. Repeated doubling
obtains the radix, and the checked tabulator constructs all its entries.
A query uses one indexed read after four ordinary index operations.
-/

namespace GMP.Cost

variable {F X Y : Type} [Field F] [DecidableEq F]

def lookup (p : X → Array Y) (addr : X → Run ℕ) (d : Y) (x : X) : Run Y :=
  bind (addr x) (fun i => read (p x) i d)

theorem Expr.lookup {p : X → Array Y} {addr : X → Run ℕ}
    (s : Scalar F Y) (v : View F p) (a : Expr F addr) (d : Y) :
    Expr F (Cost.lookup p addr d) := by
  apply Expr.bind a (q := fun t : X × ℕ => Cost.read (p t.1) t.2 d)
  exact .read s (.comp (.fst .arg) v) (.snd .arg) (.lit s d)

namespace Chunk

abbrev Tables := (ℕ × ℕ) × Array Out

def double (s : ℕ × ℕ) : Run (ℕ × ℕ) :=
  bind (add s.2 s.2) (fun r => ret (s.1,r))

def scale (b : ℕ) : Run (ℕ × ℕ) := loop b (fun _ => double) (b,1)

def build (b : ℕ) : Run Tables :=
  bind (scale b) (fun br =>
    bind (mul br.2 br.2) (fun n =>
      bind (table eval (0,1,0) (br,n)) (fun a => ret (br,a))))

theorem double_expr : Expr F double := by
  apply Expr.bind (p := fun s : ℕ × ℕ => add s.2 s.2)
    (q := fun z : (ℕ × ℕ) × ℕ => ret (z.1.1,z.2))
  · exact .idx .add (.snd .arg) (.snd .arg)
  exact .value (.pair .index .index) (.pair (.fst (.fst .arg)) (.snd .arg))

theorem scale_checked : Checked F scale := by
  have h : Expr F (fun z : ℕ × ℕ × ℕ => double z.2) := .input (.snd .arg) double_expr
  exact Checked.input (p := fun b : ℕ => (b,1))
    (q := fun z : ℕ × ℕ => loop z.1 (fun _ => double) z)
    (.save .index (.lit .index 1)) (.loop (.fst .arg) (.observe h))

theorem build_checked : Checked F build := by
  apply Checked.pipe scale_checked
    (q := fun br => bind (mul br.2 br.2) (fun n =>
      bind (table eval (0,1,0) (br,n)) (fun a => ret (br,a))))
  apply Checked.bind (p := fun br : ℕ × ℕ => mul br.2 br.2)
    (q := fun z : In => bind (table eval (0,1,0) z) (fun a => ret (z.1,a)))
  · exact .idx .mul (.snd .arg) (.snd .arg)
  exact .invoke (.pair (.pair .index .index) .index) .arg
    (table_checked (.pair .index .index) out_scalar eval_checked _)
    (.value (.split .fst .arg))

def prepare (F : Type) [Field F] [DecidableEq F] : Routine F ℕ Tables :=
  ⟨build,build_checked⟩

theorem scale_eq (b : ℕ) : scale b = ((b,2^b),1+4*b) := by
  have aux (i : ℕ) : loop i (fun _ => double) (b,1) = ((b,2^i),1+4*i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [loop_succ,ih]
      simp only [double,add,bind,ret,pow_succ,Nat.mul_two,Prod.mk.injEq,true_and]
      omega
  exact aux b

def data (b : ℕ) : Array Out := (table eval (0,1,0) ((b,2^b),2^b*2^b)).1

@[simp] theorem data_size (b : ℕ) : (data b).size = 2^b*2^b :=
  table_size _ _ _ _

theorem build_eq (b : ℕ) :
    build b = (((b,2^b),data b),8 + 4*b + (21 + 55*b) * (2^b * 2^b)) := by
  rw [build,scale_eq]
  simp only [bind,mul,ret,table_cost,eval_eq,Finset.sum_const,Finset.card_range,
    data,Prod.mk.injEq,true_and]
  ring

def entry (r a m : X → Run ℕ) (t : X → Array Out) : X → Run Out :=
  lookup t (binary Cost.add (binary Cost.mul r (binary Cost.mod a r))
    (binary Cost.mod m r)) (0,1,0)

theorem entry_expr {r a m : X → Run ℕ} {t : X → Array Out}
    (hr : Expr F r) (ha : Expr F a) (hm : Expr F m) (ht : View F t) :
    Expr F (entry r a m t) :=
  .lookup out_scalar ht (.binary .add (.binary .mul hr (.binary .mod ha hr))
    (.binary .mod hm hr)) _

theorem addr_lt {r a m : ℕ} (ha : a < r) (hm : m < r) : r*a+m < r*r := by
  have h := Nat.mul_le_mul_left r (show a+1 ≤ r from ha)
  rw [Nat.mul_succ] at h
  omega

theorem entry_eq (b : ℕ) (a m : X → ℕ) (x : X) :
    entry (ref (fun _ => 2^b)) (ref a) (ref m) (fun _ => data b) x =
      (extract (a x) (m x) b,14) := by
  have pos : 0 < 2^b := Nat.two_pow_pos _
  have ha := Nat.mod_lt (a x) pos
  have hm := Nat.mod_lt (m x) pos
  have h := table_read eval (0,1,0) (b,2^b) _ (addr_lt ha hm)
  rw [eval_eq,Nat.mul_add_div pos,Nat.div_eq_of_lt hm,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hm,extract_mod] at h
  unfold entry lookup
  change ((read (data b) (2^b*(a x%2^b) + m x%2^b) (0,1,0)).1,14) = _
  unfold data
  rw [h]

end Chunk
end GMP.Cost
