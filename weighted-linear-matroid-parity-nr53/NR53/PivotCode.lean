import NR53.Contract
import NR53.OneRow

/-! Runtime of pivoting: locating an entry uses a column pass, and the
residual costs a rectangular array pass. -/
set_option autoImplicit false
namespace NR53.Pivot
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {T : I → ℝ}

theorem paid_row (r k : I → ℕ) (X : I → Grid F)
    (ht : Budget T) (hr : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => ((r i,k i),X i)) (fun i => row (r i) (k i) (X i)) T := by
  let a := fun i => ((r i,k i),X i)
  have s := Paid.input (F := F) (a := a) (T := T)
  have x := Fixed.var (F := F) (X := (ℕ × ℕ) × Grid F)
  have y := Fixed.var (F := F) (X := ((ℕ × ℕ) × Grid F) × ℕ)
  have col := Fixed.payTab x.fst.fst (.lit 0)
    ((y.fst.snd.get y.snd).get y.fst.fst.snd) a ht hr
  apply ((s.fst.fst.pair col).seq (Elim.paid_find r _ ht hr)).congr
  intro i
  have aux (u : ℕ) (h : u ≤ r i) :
      scan (r i) (fun j z => if tab 0 (r i) (fun l => X i l (k i)) j = 0 then z else j) u =
      scan (r i) (fun j z => if X i j (k i) = 0 then z else j) u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [scan,scan,ih (by omega),tab_in _ _ (by omega : u < r i)]
  exact aux _ le_rfl

abbrev Arg (F : Type) := (ℕ × ℕ × ℕ) × Grid F

theorem paid_drop (r n k : I → ℕ) (X : I → Grid F) (ht : Budget T)
    (h : ∀ i, (r i:ℝ) ≤ T i ∧ (n i:ℝ) ≤ T i ∧ (r i:ℝ)*n i ≤ T i) :
    Paid F (fun i => ((r i,n i,k i),X i))
      (fun i => (row (r i) (k i) (X i),drop (r i) (n i) (k i) (X i))) T := by
  let a := fun i => ((r i,n i,k i),X i)
  have s := Paid.input (F := F) (a := a) (T := T)
  have b := ((s.fst.fst.pair s.fst.snd.snd).pair s.snd).seq
    (paid_row r k X ht (fun i => (h i).1))
  have z := Fixed.var (F := F) (X := Arg F × ℕ)
  have u := Fixed.var (F := F) (X := ((Arg F × ℕ) × ℕ) × ℕ)
  have y := u.fst.fst
  have j := y.fst.fst.snd.snd
  have p := y.fst.snd.get y.snd
  have v := y.fst.snd.get u.fst.snd
  have e := (v.get u.snd).sub (((p.get u.snd).div (p.get j)).mul (v.get j))
  exact b.pair ((s.pair b).seq
    (Fixed.payRect z.fst.fst.fst z.fst.fst.snd.fst e _ ht h))

theorem paid_pair (r m : I → ℕ) (X : I → Grid F) (ht : Budget T)
    (h : ∀ i, (r i:ℝ) ≤ T i ∧ ((2*(m i+1):ℕ):ℝ) ≤ T i ∧
      (r i:ℝ)*((2*(m i+1):ℕ):ℝ) ≤ T i) :
    Paid F (fun i => ((r i,m i),X i))
      (fun i => (possible (r i) (m i) (X i),contract (r i) (m i) (X i))) T := by
  let a := fun i => ((r i,m i),X i)
  let n := fun i => 2*(m i+1)
  have s := Paid.input (F := F) (a := a) (T := T)
  have z := Fixed.var (F := F) (X := (ℕ × ℕ) × Grid F)
  have b := (Fixed.num 2).times (z.fst.snd.inc (.num 1))
  have k := (Fixed.num 2).times z.fst.snd
  have l := k.inc (.num 1)
  have x := ((z.fst.fst.pair (b.pair k)).pair z.snd).paid a ht
  have f := x.seq (paid_drop r n (fun i => 2*m i) X ht h)
  have y := (z.fst.fst.pair (b.pair l)).paid a ht
  have g := (y.pair f.snd).seq (paid_drop r n (fun i => 2*m i+1)
    (fun i => leg1 (r i) (m i) (X i)) ht h)
  have u := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have ok := Fixed.by_test (u.snd.fst.lt u.fst) (u.snd.snd.lt u.fst) (Fixed.bit false)
  exact ((s.fst.fst.pair (f.fst.pair g.fst)).thenFixed ok ht).pair g.snd

end NR53.Pivot
