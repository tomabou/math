import WLMI.NumberHeight.Dispatch

/-! # The same bound applies to all layers, regardless of their partial products -/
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

theorem matrix_rows (C : Machine K) (H : ℕ) (A : Tab K N N) :
    C.out (tree (rowsCode (K:=K) (N:=N)).program) (.prod (.nat H) (C.matrix A)) =
      rowsRepr C (rows H A) :=
  C.repr (p:=rowsCode) (Twin.Proofs.WLMI.Design.Power.rowsCode C.link) (H,A)

theorem empty_valid (C : Machine K) (k : ℕ) : Valid C k (message C []) := by
  simp [Valid,message]

theorem send_safe (L : Laws C) (hn : 0 < N) (hp : 0 < P) (H T : ℕ) (h : S ≤ 2^k)
    (A : Tab K N N) (x : V) (ha : ∀ i j, C.small k (C.code (A i j))) :
    C.safe k (tree (sendCode (K:=K) hn hp).program)
      (bundle H S T (.prod (C.matrix A) x)) := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Build.limit,bundle]
    threadOut C
    rw [matrix_rows]
    exact send_rows L hn P H T h _
  · simp only [Build.limit,bundle]
    threadOut C
    rw [matrix_rows]
    change C.safe k _ (.prod x (C.out _ (bundle H S T (rowsRepr C (rows H A)))))
    rw [read_rows]
    apply tasks L hp _ _ (fun _ => h)
    intro q
    simp only [dispatch]
    split
    · exact valid_make _ (ha _) H
    · exact empty_valid C k

end WLMI.ThreadBits.Indexing
