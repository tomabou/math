import NR53.Axial
import NR53.Argmax

/-! Computing the pivot rows in a single pass per pair. -/
set_option autoImplicit false
namespace NR53.Legs
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {e : ℕ}

abbrev Data (F : Type) := Input F × Mem ℤ
abbrev Result (F : Type) := Grid F × Mem ℤ × Mem ℤ

def present (x : Input F) (i j : ℕ) :=
  if x.2.1 j (2*i) = 0 then
    if x.2.1 j (2*i+1) = 0 then false else true
  else true

def leaders (x : Data F) :=
  tab 0 x.1.pairs (fun i => largest (present x.1 i) x.2 x.1.rows)

theorem present_iff (x : Input F) (i : Fin x.pairs) (j : Fin x.rows) :
    present x i j ↔ ActiveRow x.matrix i j := by
  simp only [ActiveRow,present,Input.matrix,Matrix.of_apply,leg,Bool.false_eq_true,
    ite_false,ite_true,add_zero]
  split_ifs <;> simp_all

theorem leader (x : Data F) (D : Prices x.1.rows e) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) :
    ∃ q, Leader x.1.matrix D q ∧ ∀ i, (q i).val = leaders x i.val := by
  have small (i : Fin x.1.pairs) : leaders x i.val < x.1.rows := by
    rw [leaders,tab_in _ _ i.isLt]
    have := largest_bound (present x.1 i.val) x.2 x.1.rows
    omega
  let q := fun i : Fin x.1.pairs => (⟨leaders x i.val,small i⟩ : Fin x.1.rows)
  refine ⟨q,?_,fun _ => rfl⟩
  intro i j a
  rw [← present_iff,eq,eq]
  simp only [q,leaders,tab_in _ _ i.isLt]
  exact largest_spec _ _ _ _ j.isLt ((present_iff _ _ _).mpr a)

variable {T : I → ℝ}

theorem paid_leaders (a : I → Data F) (ht : Budget T)
    (bound : ∀ i, ((a i).1.pairs:ℝ) * ((a i).1.rows+1:ℝ) ≤ T i) :
    Paid F a (fun i => leaders (a i)) T := by
  let n := fun i => (a i).1.pairs
  let U := fun i => ((a i).1.rows+1:ℝ)
  let f := fun i k => largest (present (a i).1 k) (a i).2 (a i).1.rows
  have hu : Budget U := by intro i; unfold U; simp
  have x := Fixed.var (F := F) (X := Data F)
  apply Paid.tabulate (n := n) (f := f) ht hu 1 (by simpa using bound)
    (x.fst.fst.snd.paid a ht) ((Fixed.num 0).paid a ht)
  have t := Fixed.var (F := F) (X := Data F × ℕ)
  have y := Fixed.var (F := F) (X := (Data F × ℕ) × ℕ)
  have u := y.fst.fst.fst.snd.fst.get y.snd
  have k := (Fixed.num 2).times y.fst.snd
  have g := Fixed.by_test (u.get k).isZero
    (Fixed.by_test (u.get (k.inc (.num 1))).isZero (.bit false) (.bit true)) (.bit true)
  exact Fixed.argmax t.fst.fst.fst.fst g (y.fst.fst.snd.get y.snd)
    (fun j : Tick n => (a j.1,j.2.val)) (fun j => hu j.1)
    (fun j => le_add_of_nonneg_right zero_le_one)

end NR53.Legs
