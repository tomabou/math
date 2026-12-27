import WLMI.ThreadBits.FitLaws
import WLMI.WeightBits.Sums

/-! # Rational estimates for the graph rates and forest widths -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

theorem realPrice {r : ℝ} (h : RealHeight r b) (hb : b ≤ k) : costReal r ≤ 2^k := by
  obtain ⟨q,rfl,hq⟩ := h
  exact price_cast (hq.mono hb)

theorem integral {r : ℝ} (h : RealAt 1 b r) : RealHeight r b := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨q,rfl,hq.height (by decide) Nat.one_le_two_pow⟩

theorem enlarge {r : ℝ} (h : RealAt 1 b r) (hb : b ≤ k) : RealAt 1 k r := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨q,rfl,hq.mono hb⟩

theorem count (n : ℕ) : RealHeight n n := by
  refine ⟨(n:ℚ),by simp,?_⟩
  simp only [WeightBits.Height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  exact ⟨(Nat.lt_two_pow_self).le,Nat.one_le_two_pow⟩

theorem total {w : Wt n} (h : ∀ i, RealAt 1 b (w i)) :
    RealHeight (Ball.load w) (b+n) := by
  choose f hf ht using h
  apply integral
  refine ⟨∑ i, f i,?_,?_⟩
  · simp only [Ball.load,hf,Rat.cast_sum]
  · simpa only [Fintype.card_fin] using AtDen.sum ht

structure Eval (C : Machine K) (k : ℕ) (A : Twin.Tree) (x : V) (r : ℝ) (b : ℕ) : Prop where
  run : Runs C k A x (.real r)
  bound : RealHeight r b

variable {r v : ℝ}


theorem Eval.mul (L : Laws C) (h : Eval C k A x r b) (g : Eval C k B x v c) (hb : b ≤ k) :
    Eval C k (.seq (.pair A B) (.atom .rtimes)) x (r*v) (b+c) := by
  constructor
  · apply Runs.seq (y:=.prod (.real r) (.real v)) (h.run.pair g.run)
    exact ⟨L.real_times (.inl (realPrice h.bound hb)),C.out_atom (o:=.rtimes) rfl⟩
  · obtain ⟨q,rfl,hq⟩ := h.bound
    obtain ⟨p,rfl,hp⟩ := g.bound
    exact ⟨q*p,by simp,hq.mul hp⟩

theorem Eval.inv (L : Laws C) (h : Eval C k A x r b) (hb : b ≤ k) :
    Eval C k (.seq A (.atom .rinv)) x r⁻¹ b := by
  refine ⟨h.run.seq ?_,h.bound.inv⟩
  exact ⟨L.real_inv (realPrice h.bound hb),C.out_atom (o:=.rinv) rfl⟩

theorem Eval.div (L : Laws C) (h : Eval C k A x r b) (g : Eval C k B x v c)
    (hb : b ≤ k) (hc : c ≤ k) :
    Eval C k (.seq (.pair A (.seq B (.atom .rinv))) (.atom .rtimes)) x (r/v) (b+c) := by
  rw [div_eq_mul_inv]
  exact Eval.mul L h (g.inv L hc) hb

def handle (x : V) : Twin.Link Unit Unit :=
  ⟨Eq,fun {T} _ => by
    classical
    exact if h : ℚ = T then cast (congrArg Twin.Value h) x else .unit⟩

theorem handle_eq (x : V) : (handle x).repr (K:=ℚ) () = x := by simp [handle]

theorem index (C : Machine K) (n : ℕ) (x : V) :
    Eval C k (tree (Ball.indexCost (K:=K) (X:=X) n).program) x n n := by
  refine ⟨⟨C.free rfl,?_⟩,count n⟩
  have h := C.repr (p:=Ball.indexCost n)
    (Twin.Proofs.WLMI.Ball.indexCost C.link (handle x) n) ()
  rw [handle_eq] at h
  exact h
end WLMI.ThreadBits.Fitting
