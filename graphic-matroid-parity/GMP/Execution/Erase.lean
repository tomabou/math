import GMP.Execution.Compile

/-! # Erasure also recovers the checking derivation -/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

theorem Term.sound (t : Term F X Y) : Expr F t.measured := by
  induction t with
  | value s v => exact .value s v
  | idx g p q =>
    cases g with
    | lt => exact Expr.idx (op:=Cost.lt) .lt p q
    | le => exact Expr.idx (op:=Cost.le) .le p q
    | eq => exact Expr.idx (op:=Cost.eq) .eq p q
    | add => exact Expr.idx (op:=Cost.add) .add p q
    | sub => exact Expr.idx (op:=Cost.sub) .sub p q
    | mul => exact Expr.idx (op:=Cost.mul) .mul p q
    | div => exact Expr.idx (op:=Cost.div) .div p q
    | mod => exact Expr.idx (op:=Cost.mod) .mod p q
  | field g p q =>
    cases g with
    | add => exact .field .add p q
    | sub => exact .field .sub p q
    | mul => exact .field .mul p q
    | div => exact .field .div p q
  | zero p => exact .isZero p
  | neg p => exact .neg p
  | conj p q => exact .conj p q
  | disj p q => exact .disj p q
  | read s p i d => exact .read s p i d
  | sparse => exact Sparse.probe_checked
  | size p => exact .size p
  | branch _ _ _ b p q =>
    unfold measured
    simp only [eval,erase_choose]
    exact .branch b p q
  | bind _ _ p q =>
    unfold measured
    simp only [eval,erase_join]
    exact .bind p q
  | @input X Y Z v m e p => exact Expr.input (p:=v) (q:=e.measured) m p

theorem Procedure.sound (p : Procedure F X Y) : Checked F p.measured := by
  induction p with
  | value m => exact .value m
  | observe t => exact .observe t.sound
  | @input X Y Z v m c q => exact Checked.input (p:=v) (q:=c.measured) m q
  | output _ m p => exact .output p m
  | frame _ p => exact .frame p
  | branch b _ _ p q =>
    unfold measured
    simp only [eval,erase_choose]
    exact .branch b.sound p q
  | bind t _ q =>
    unfold measured
    simp only [eval,erase_join]
    exact .bind t.sound q
  | invoke s v _ _ p q =>
    unfold measured
    simp only [eval,erase_join]
    exact .invoke s v p q
  | pipe _ _ p q =>
    unfold measured
    simp only [eval,erase_join]
    exact .pipe p q
  | alloc s n d =>
    unfold measured
    simp only [eval,fill_eq]
    exact .alloc s n d
  | extend s n d =>
    unfold measured
    simp only [eval,erase_post,fill_eq]
    exact .extend s n d
  | update s a i d => exact .update s a i d
  | store s a i d => exact .store s a i d
  | reserve => exact Sparse.reserve_checked
  | sparseWrite =>
    unfold measured
    simp only [eval,Table.write_eq]
    exact Sparse.setAt_checked
  | fresh s => exact .newArray s
  | append s => exact .appendCell s
  | exchange s =>
    unfold measured
    simp only [eval,exchange_eq]
    exact .exchangeCell s
  | loop m _ q =>
    unfold measured
    simp only [eval,repeat_eq]
    exact .loop m q
  | untilFlag m _ q =>
    unfold measured
    simp only [eval,stop_eq]
    exact .repeatUntil m q

/-- A certificate for a time function exists precisely when there is a
single syntax tree realizing it by counting individual events. -/
theorem checked_iff {p : X → Run Y} :
    Checked F p ↔ ∃ c : Procedure F X Y, ∀ x, erase (c.eval x) = p x := by
  constructor
  · exact fun h => traces ⟨p,h⟩
  rintro ⟨c,eq⟩
  have : c.measured = p := funext eq
  exact this ▸ c.sound

end GMP.Execution
