import WLMI.NumberHeight.Select

/-! # The final summations use a list of unit coefficients -/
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

theorem unite (C : Machine K) (P j : ℕ) :
    C.out (tree (unitCode (K:=K) P).program) (.nat j) = .stack (message C (units K P j)) :=
  C.repr (p:=unitCode P) (Twin.Proofs.WLMI.Design.Power.unitCode C.link P) j

theorem columns_out (C : Machine K) (P j : ℕ) (a : Row K) :
    C.out (tree (columnsCode (K:=K) P).program) (.prod (.nat j) (.stack (message C a))) =
      pack C (columns P j a) :=
  C.repr (p:=columnsCode P) (Twin.Proofs.WLMI.Design.Power.columnsCode C.link P) (j,a)

theorem columns_ok (L : Laws C) (P : ℕ) (hj : j ≤ 2^k) (x : V) :
    C.safe k (tree (columnsCode (K:=K) P).program) (.prod (.nat j) x) := by
  apply C.table; intro i
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply timesNat L _ rfl rfl
  threadOut C
  exact hj

theorem units_valid (C : Machine K) (P j : ℕ) (hk : 1 ≤ k) (q : Fin P) :
    Valid C k (message C (columns P j (units K P j) q).1) := by
  simp only [columns]
  split
  · apply valid_make
    intro i
    exact C.literal ⟨1,hk,by simp⟩
  · exact empty_valid C k

theorem together_safe (L : Laws C) (hp : 0 < P) (hi : i ≤ 2^k) (hj : j ≤ 2^k)
    (hk : 1 ≤ k) (x : V) (w : Vec K P) (h : ∀ i, C.small k (C.code (w i))) :
    C.safe k (tree (togetherCode (K:=K) hp).program) (block i j x (values C w)) := by
  apply C.seq
  · apply C.pair (enclosed_safe L hp hi hj x w h)
    apply C.seq (C.free rfl)
    simp only [block]
    threadOut C
    exact columns_ok L P hj _
  · simp only [block]
    threadOut C
    rw [unite,columns_out]
    exact tasks L hp _ _ (fun _ => Nat.one_le_pow _ _ (by decide)) (units_valid C P j hk)

end WLMI.ThreadBits.Indexing
