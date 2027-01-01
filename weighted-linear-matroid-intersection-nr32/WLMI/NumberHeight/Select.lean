import WLMI.NumberHeight.Digit

/-! # The contraction always reads one side from a jointly bounded vector -/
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

theorem timesLeft (L : Laws C) (hp : PivotBits.TraceCheck.plain p = true)
    (hq : C.safe k q x) (h : (C.out p x).natural ≤ 2^k) :
    C.safe k (.seq (.pair p q) (.atom .nmul)) x := by
  apply C.seq (C.pair (C.free hp) hq)
  rw [C.out_pair]
  exact L.numeric rfl ((Nat.min_le_left _ _).trans h)

abbrev values (C : Machine K) (v : Vec K P) : V := .array fun i => C.code (v i)

theorem accessed (hp : 0 < P) (w : Vec K P) (x : V) (h : ∀ i, C.small k (C.code (w i))) :
    C.small k ((values C w).read
      (C.out (tree (addrCode (K:=K) hp).program) (C.out (.atom .nadd) x)).natural) := by
  rw [C.out_atom (o:=.nadd) rfl]
  simp only [Instruction.apply,address,Value.natural,Value.read,dite_eq_left (addr hp _).isLt]
  exact h _

theorem enclosed_safe (L : Laws C) (hp : 0 < P) (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (x : V) (w : Vec K P) (h : ∀ i, C.small k (C.code (w i))) :
    C.safe k (tree (enclosedCode (K:=K) hp).program) (block i j x (values C w)) := by
  apply C.table; intro q
  refine C.times_right (C.free rfl) ?_ ?_
  · repeat' first | exact C.free rfl | refine timesLeft L rfl ?_ ?_ | apply C.seq | apply C.pair
    all_goals threadOut C
    all_goals first | exact hi | exact hj
  · simp only [addrC,Build.nadd,block]
    threadOut C
    exact accessed hp w _ h

theorem exposed_safe (L : Laws C) (hp : 0 < P) (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (x : V) (w : Vec K P) (h : ∀ i, C.small k (C.code (w i))) :
    C.safe k (tree (exposedCode (K:=K) hp).program) (block i j x (values C w)) := by
  apply C.table; intro q
  refine C.times_right (C.free rfl) ?_ ?_
  · repeat' first | exact C.free rfl | refine timesLeft L rfl ?_ ?_ | apply C.seq | apply C.pair
    all_goals threadOut C
    all_goals first | exact hi | exact hj
  · simp only [addrC,Build.nadd,block]
    threadOut C
    exact accessed hp w _ h

end WLMI.ThreadBits.Indexing
