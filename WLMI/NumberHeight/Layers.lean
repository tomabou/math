import WLMI.NumberHeight.Ship

/-! # Reusing a sparse operand bound throughout a sequence of layers -/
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

theorem address (C : Machine K) (hn : 0 < N) (i : ℕ) :
    C.out (tree (addrCode (K:=K) hn).program) (.nat i) = .nat (addr hn i).val :=
  C.repr (p:=addrCode hn) (Twin.Proofs.WLMI.Design.addrCode C.link hn) i

def album (C : Machine K) (A : Book K N) : V := .array fun i => C.matrix (A i)

theorem chain_safe (L : Laws C) (hn : 0 < N) (hp : 0 < P) (H T R : ℕ) (h : S ≤ 2^k)
    (A : Book K N) (x : V) (ha : ∀ i j l, C.small k (C.code (A i j l))) :
    C.safe k (tree (chainCode (K:=K) hn hp R).program)
      (bundle H S T (.prod (album C A) x)) := by
  apply C.fold_all (C.free rfl)
  intro i y
  apply C.seq (C.free rfl)
  simp only [chainStep,Build.limit,bundle,addrC,finC]
  threadOut C
  rw [C.out_atom (o:=.val R) rfl]
  simp only [Instruction.apply,address,album,Value.read,dite_eq_left (addr hn i.val).isLt]
  exact send_safe L hn hp H T h _ y (ha (addr hn i.val))

end WLMI.ThreadBits.Indexing
