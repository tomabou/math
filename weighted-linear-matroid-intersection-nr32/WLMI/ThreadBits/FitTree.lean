import WLMI.ThreadBits.FitEngine

/-! # The zero budget variant of the quantile compiler -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}


private theorem supply {D : Twin.Tree} {r : ℝ} (ha : C.safe k A x) (hb : C.safe k B x)
    (e : Eval C k D x r b) (h : b ≤ k) :
    Provides C k (.pair A (.pair B D)) x (fun z => Priced k z.snd.snd) := by
  refine ⟨C.pair ha (C.pair hb e.run.check),?_⟩
  rw [C.out_pair,C.out_pair,e.run.value]
  exact realPrice e.bound h

theorem prepared (L : Laws C) (hk : 4*(m+n+1) ≤ k) (x : V) :
    Provides C k (tree (Ball.prepareCode (K:=K) (m:=m) (n:=n)).program) x
      (fun z => Priced k z.snd.snd) := by
  have e := large (X:=Ball.Graph m n × Wt n) L m n x (by omega : 4 ≤ k)
  have g := Eval.div L (one (k:=k) C x) e (Nat.zero_le _) hk
  exact supply (C.free rfl) (C.free rfl) g (by omega)

theorem spanning (L : Laws C) {P : Ball.Engine K m n J} (hp : Engine C k P) (i : Fin n)
    (hk : 4*(m+n+1) ≤ k) (x:V) :
    C.safe k (tree (Ball.treeCode P i).program) x := by
  have h := prepared L hk x
  have e := large (X:=Ball.Graph m n × Wt n) L m n x (by omega : 4 ≤ k)
  exact C.seq (C.seq (C.pair (C.free rfl)
    (C.pair (C.seq h.check (hp _ h.result)) (Eval.mul L e e hk).run.check))
    (C.free rfl)) (C.free rfl)

end WLMI.ThreadBits.Fitting
