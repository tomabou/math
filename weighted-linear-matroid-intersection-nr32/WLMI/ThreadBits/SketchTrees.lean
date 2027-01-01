import WLMI.ThreadBits.DelayTests

/-! # Balanced sparse-query trees with unrestricted contents -/
noncomputable section
namespace WLMI.ThreadBits.Trees
open WLMI.History WLMI.Sketch WLMI.Model
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K D Q : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
    {C : Machine K} {k l n m a b d t u a' b' u' j : ℕ}
    {I : Interface K D Q d t} {A : Forest I m l a b u} {B : Forest I n l a' b' u'}
    {x y : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Sound (C : Machine K) (A : Forest I m l a b u) : Prop where
  make : plain (tree A.make.program) = true
  change : plain (tree A.change.program) = true
  total : plain (tree A.total.program) = true
  lookup : ∀ {j x y}, (∀ z, C.safe j (tree I.test.program) (.prod x z)) →
    C.safe j (tree A.lookup.program) (.prod x y)

theorem plain_sum {a b c : Twin.Tree} (ha : plain a = true) (hb : plain b = true)
    (hc : plain c = true) : plain (.sum a b c) = true := by
  rw [plain,ha,hb,hc]; rfl

theorem detect (l : ℕ) (h : ∀ z, C.safe j (tree I.test.program) (.prod x z)) :
    C.safe j (tree (detectCode (l:=l) I).program) (.prod x y) := by
  apply C.fold_all (C.free rfl)
  intro i v
  apply C.branch
  · apply C.seq
    · apply C.seq (C.free rfl)
      threadOut C
      exact h _
    · exact C.free rfl
  · exact C.free rfl
  · exact C.free rfl

theorem singleton (C : Machine K) (I : Interface K D Q d t) (l : ℕ) :
    Sound C (Sketch.singleton (l:=l) I) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j x y h
  exact C.branch (detect l h) (C.free rfl) (C.free rfl)

theorem Sound.limit (h : Sound C A) (ha : a ≤ a') (hb : b ≤ b') (hu : u ≤ u') :
    Sound C (A.limit ha hb hu) :=
  ⟨h.make,h.change,h.total,h.lookup⟩

theorem node (ha : Sound C A) (hb : Sound C B) (hi : plain (tree I.plus.program) = true) :
    plain (tree (nodeCode A B).program) = true := by
  apply fork
  · apply cat (fork (cat rfl ha.total) (cat rfl hb.total))
    exact cat rfl hi
  · rfl

theorem combine (L : Laws C) (ha : Sound C A) (hb : Sound C B)
    (hi : plain (tree I.plus.program) = true) (hm : 0 < m) (hn : 0 < n) :
    Sound C (Sketch.combine A B hm hn) := by
  have hw := node ha hb hi
  refine ⟨?_,?_,rfl,?_⟩
  · exact cat (fork (cat rfl ha.make) (cat rfl hb.make)) hw
  · exact plain_sum rfl (cat (fork (cat rfl ha.change) rfl) hw)
      (cat (fork rfl (cat rfl hb.change)) hw)
  intro j x y h
  apply C.branch
  · apply C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (C.free ha.total)))
    threadOut C
    exact detect l h
  · apply L.option
    · apply C.seq (C.free rfl)
      threadOut C
      exact ha.lookup h
    · exact fun _ => C.free rfl
    · exact fun _ _ => C.free rfl
  · apply L.option
    · apply C.seq (C.free rfl)
      threadOut C
      exact hb.lookup h
    · exact fun _ => C.free rfl
    · exact fun _ _ => C.free rfl

end WLMI.ThreadBits.Trees
end
