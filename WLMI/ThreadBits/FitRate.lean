import WLMI.ThreadBits.FitNumbers

/-! # Rates, products of counts and reciprocals -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

theorem load (C : Machine K) (w : Wt n) (h : ∀ i, RealAt 1 b (w i)) :
    Eval C k (tree (Ball.loadCode (K:=K) (n:=n)).program) ((Shape.wt n).repr w)
      (Ball.load w) (b+n) :=
  ⟨⟨C.free rfl,C.repr (p:=Ball.loadCode)
      (Twin.Proofs.WLMI.Ball.loadCode C.link) w⟩,total h⟩

theorem radius (L : Laws C) (w : Wt n) (h : ∀ i, RealAt 1 b (w i))
    (hk : b+n+(96+j) ≤ k) :
    Eval C k (tree (Ball.radiusCode (K:=K) (n:=n) j).program) ((Shape.wt n).repr w)
      (Ball.radius w j) (b+n+(96+j)) := by
  let x := (Shape.wt n).repr (K:=ℚ) w
  have g := Eval.mul L (index (X:=Wt n) C 96 x) (index (X:=Wt n) C j x) (by omega : 96 ≤ k)
  have e := Eval.div L (load (k:=k) C w h) g (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at e
  exact e

theorem rate (L : Laws C) (w : Wt n) (h : ∀ i, RealAt 1 b (w i))
    (hk : 4+J+(b+n+(96+j)) ≤ k) :
    Eval C k (tree (Ball.rateCode (K:=K) (n:=n) j J).program) ((Shape.wt n).repr w)
      (Ball.rate w j J) (4+J+(b+n+(96+j))) := by
  let x := (Shape.wt n).repr (K:=ℚ) w
  have g := Eval.mul L (index (X:=Wt n) C 4 x) (index (X:=Wt n) C J x) (by omega : 4 ≤ k)
  have e := Eval.div L g (radius L w h (j:=j) (k:=k) (by omega)) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at e
  exact e


theorem mul_safe (L : Laws C) (ha : C.safe k A x) (hb : C.safe k B x)
    (h : Priced k (C.out A x) ∨ Priced k (C.out B x)) :
    C.safe k (.seq (.pair A B) (.atom .rtimes)) x := by
  apply C.seq (C.pair ha hb)
  rw [C.out_pair]
  exact L.real_times h

theorem large (L : Laws C) (m n : ℕ) (x : V) (h : 4 ≤ k) :
    Eval C k (tree (Ball.largeCode (K:=K) (X:=X) m n).program) x
      (Ball.large m n) (4*(m+n+1)) := by
  constructor
  · constructor
    · apply mul_safe L (C.free rfl) (C.free rfl)
      left
      exact (index (X:=X) (k:=k) C 4 x).run.value.symm ▸ realPrice (count 4) h
    · have e := C.repr (p:=Ball.largeCode m n)
        (Twin.Proofs.WLMI.Ball.largeCode C.link (handle x) m n) ()
      rw [handle_eq] at e
      exact e
  · simpa only [Ball.large,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      using count (4*(m+n+1))

theorem one (C : Machine K) (x : V) : Eval C k (.atom .one) x 1 0 :=
  ⟨⟨C.free rfl,C.out_atom (o:=.one) rfl⟩,integral (RealAt.one Nat.one_le_two_pow)⟩

end WLMI.ThreadBits.Fitting
