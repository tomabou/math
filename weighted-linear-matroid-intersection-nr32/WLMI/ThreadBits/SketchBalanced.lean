import WLMI.ThreadBits.SketchTrees

/-! # Pool construction, deletion and search on the actual balanced forest -/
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

theorem transport (hn : m=n) (ha : a=a')
    {e : Forest I m l a b u = Forest I n l a' b u}
    {B : Forest I n l a' b u} (h : Sound C B) :
    Sound C (e.mpr B) := by
  subst n a'
  exact h

theorem balanced (L : Laws C) (hi : plain (tree I.plus.program) = true)
    (l k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Sound C (Sketch.balanced I l k hp hm) := by
  induction k generalizing m with
  | zero =>
    have : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    exact (singleton C I l).limit _ _ _
  | succ k ih =>
    by_cases hn : m = 1
    · subst m
      exact (singleton C I l).limit _ _ _
    · rw [pow_succ] at hm
      let c := m/2
      let e := m-c
      have ec : 0 < c := by unfold c; omega
      have ee : 0 < e := by unfold e c; omega
      have hc : c ≤ 2^k := by unfold c; omega
      have he : e ≤ 2^k := by unfold e c; omega
      have hx : m = c+e := by unfold e c; omega
      have p := combine L (ih ec hc) (ih ee he) hi ec ee
      unfold Sketch.balanced
      simp only [Nat.recAux, dite_eq_right hn]
      apply transport hx (congrArg (fun w => cost d l (k+1)*w) hx)
      · exact p.limit _ _ _

theorem plain_branch {u v w : Twin.Tree} (ha : plain u = true) (hb : plain v = true)
    (hc : plain w = true) : plain (.branch u v w) = true := by rw [plain,ha,hb,hc]; rfl

theorem Sound.load (ha : Sound C A) (hi : plain (tree I.nil.program) = true)
    (hm : m ≤ n) (hn : 0 < n) :
    plain (tree (Sketch.loadCode A hm hn).program) = true := by
  apply fork rfl
  apply cat _ ha.make
  change (true && true && (true && plain (tree I.nil.program))) = true
  rw [hi]; rfl

theorem Sound.erase (ha : Sound C A) (hi : plain (tree I.nil.program) = true) :
    plain (tree (Sketch.eraseCode A).program) = true := by
  exact fork rfl (cat (fork rfl (fork rfl (cat rfl hi))) ha.change)

theorem Sound.pick (ha : Sound C A) (L : Laws C)
    (h : ∀ z, C.safe j (tree I.test.program) (.prod x z)) :
    C.safe j (tree (Sketch.pickCode A).program) (.prod y x) := by
  apply L.option
  · apply C.seq (C.free rfl)
    threadOut C
    exact ha.lookup h
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free rfl

end WLMI.ThreadBits.Trees
end
