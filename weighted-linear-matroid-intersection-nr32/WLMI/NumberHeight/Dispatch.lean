import WLMI.NumberHeight.Queries

/-! # The row sent to a job contains only coefficients of its generating matrix -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H S T : ℕ}

theorem valid_make (r : Fin N → K) (h : ∀ j, C.small k (C.code (r j))) (H : ℕ) :
    Valid C k (message C (make H r)) := by
  unfold make
  induction List.finRange N with
  | nil => simp [Valid,message]
  | cons j js ih =>
    rw [List.foldr_cons]
    split
    · exact ih
    split
    · exact ih
    intro x hx
    rcases List.mem_cons.mp (show x ∈ Value.prod (.nat j.val) (C.code (r j)) :: _ from hx)
      with rfl | he
    · exact h j
    · exact ih _ he

abbrev rowsRepr (C : Machine K) (w : Fin N → Row K) : V :=
  .array fun i => .stack (message C (w i))

def bundle (H S T : ℕ) (data : V) : V :=
  .prod (.nat H) (.prod (.nat S) (.prod (.nat T) data))

theorem send_rows (L : Laws C) (hn : 0 < N) (P H T : ℕ) (h : S ≤ 2^k)
    (w : Fin N → Row K) :
    C.safe k (tree (dispatchCode (K:=K) hn P).program) (bundle H S T (rowsRepr C w)) := by
  apply C.table; intro i
  repeat' first | exact C.free rfl | apply timesNat L _ rfl rfl | apply C.seq | apply C.pair
  threadOut C
  exact h

open Twin.Proofs.WLMI.Design.Power in
theorem read_rows (C : Machine K) (hn : 0 < N) (P H S T : ℕ) (w : Fin N → Row K) :
    C.out (tree (Power.dispatchCode (K:=K) hn P).program) (bundle H S T (rowsRepr C w)) =
      pack C (dispatch hn P H S T w) :=
  C.repr (p:=Power.dispatchCode hn P) (Twin.Proofs.WLMI.Design.Power.dispatchCode C.link hn P)
    (H,S,T,w)

end WLMI.ThreadBits.Indexing
