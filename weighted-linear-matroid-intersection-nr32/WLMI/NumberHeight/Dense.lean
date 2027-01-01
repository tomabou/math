import WLMI.NumberHeight.Passes

/-! # The one-layer dense case and its replicated table -/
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
variable {H M : ℕ}

theorem dense_safe (D : Numbers C) (hn : 0 < N) (hp : 0 < P)
    (hh : 0 < H) (he : H ≤ 2^k) (hs : H^d*M ≤ P) (hb : P ≤ 2^k)
    (A : Tab K N N) (x : V) (ha : ∀ i j, C.small k (C.code (A i j))) :
    C.safe k (tree (denseCode (K:=K) hn hp d).program) (block H M (C.matrix A) x) := by
  apply C.seq (C.free rfl)
  simp only [Build.replicate,Build.table,block]
  threadOut C
  rw [D.fit.table]
  threadOut C
  exact amplify_safe D.laws hn hp 1 hh he hs hb (fun _ => A) x (fun _ => ha)

end WLMI.ThreadBits.Indexing
