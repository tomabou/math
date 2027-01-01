import WLMI.ColorHeight.RankTransfer
import WLMI.Weights.Policy

/-! # Lexicographic regrouping never increases the dimension bound -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight WLMI.Flag Twin
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {k q n m t j r l : ℕ} {x : V}

namespace Ranks

theorem lex (p u : Price n) (h : n+n ≤ 2^k) : Ranks k (Flag.lex p u) := by
  intro i
  rw [Flag.lex_eq]
  have small (s : Finset (Color (Fin n))) : costReal (s.card : ℝ) ≤ 2^k := by
    have hx : s.card ≤ 2^k := by
      apply le_trans (Finset.card_le_univ _)
      simpa [Color,two_mul,mul_two] using h
    have hq : WeightBits.Height (s.card : ℚ) k := by
      refine WeightBits.AtDen.height ?_ (d:=1) (by decide) (Nat.two_pow_pos _)
      exact ⟨(s.card : ℤ),hx,by simp⟩
    simpa using price_cast hq
  exact small _

theorem rewrite (p u : Price n) (y : Notes (Fin n)) (h : n+n ≤ 2^k) :
    Ranks k (rewriteNote p u y).1 := lex _ _ h

theorem graft (z : Flag.Returned K n) (h : n+n ≤ 2^k) :
    Ranks k (Flag.graft z).2.1 := lex _ _ h

omit [Field K] [DecidableEq K] in
theorem patch (s : Reply K n) (d : Memo n) (y : Wt n) (h : n+n ≤ 2^k) :
    Ranks k (Flag.patchD s d y).2.1 := lex _ _ h

end Ranks

namespace Laws

theorem lift_price (L : Laws C) (j : ℕ) (hj : j ≤ k) :
    C.safe k (tree (Flag.liftPriceCode (K:=K) j).program) x := by
  apply L.scaled _ j hj
  exact C.free rfl

theorem life (L : Laws C) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    C.safe k (tree (Flag.lifeCode (K:=K) (n:=n) i j).program) x := by
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (L.lift_price i hi)) (C.seq (C.free rfl) (L.lift_price j hj))

theorem lower (L : Laws C) {f : X → ℝ} (p : Model.Build K f t) (j : ℕ)
    (hj : j ≤ k) (hp : C.safe k (tree p.program) x) :
    C.safe k (tree (Flag.lowerCode j p).program) x := by
  change C.safe k (.seq (.pair (tree p.program) (.seq
    (tree (Flag.powerOfTwo (K:=K) (X:=X) j).program) (.atom .rinv))) (.atom .rtimes)) x
  rw [pow_tree]
  have h2 : WeightBits.Height (2:ℚ) 1 := by unfold WeightBits.Height; decide
  have hv := (h2.pow j).mono (show 1*j ≤ k by omega)
  apply C.seq
  · apply C.pair hp
    apply C.seq (C.free (Machine.doubling_plain j))
    rw [C.doublings]
    apply L.real_inv
    change costReal ((2:ℝ)^j) ≤ 2^k
    simpa using price_cast hv
  · rw [C.out_pair,C.out_seq,C.doublings,C.out_atom (o:=.rinv) rfl]
    apply L.real_times
    right
    change costReal ((2:ℝ)^j)⁻¹ ≤ 2^k
    simpa using price_cast hv.inv

theorem digit_input (L : Laws C) (j : ℕ) (hj : j ≤ k) :
    C.safe k (tree (Flag.digitInput (K:=K) (n:=n) j).program) x := by
  apply C.seq (C.free rfl)
  apply C.pair
  · apply L.scaled _ j hj
    exact C.free rfl
  · exact C.free rfl

theorem feed (L : Laws C) (j : ℕ) (hj : j ≤ k) :
    C.safe k (tree (Copanel.feedCode (K:=K) (n:=n) (r:=r) (l:=l) j).program) x := by
  apply C.pair (C.free rfl)
  apply C.pair
  · apply L.scaled _ j hj
    exact C.free rfl
  · exact C.free rfl

theorem publication (L : Laws C) (j : ℕ) (hj : j ≤ k)
    (hy : Args (Priced k) x.snd.snd.snd.fst.snd.fst.snd) :
    C.safe k (tree (Flag.publishCode (K:=K) (n:=n) j).program) x := by
  apply C.seq
  · apply C.pair
    · apply C.seq (C.free rfl)
      apply L.digit_output (q:=n)
      threadOut C
      exact hy
    · apply L.scaled _ j hj
      exact C.free rfl
  · exact C.free rfl

theorem give (L : Laws C) (j : ℕ) (hj : j ≤ k)
    (hy : Args (Priced k) x.snd.snd.snd.fst.snd) :
    C.safe k (tree (Copanel.giveCode (K:=K) (n:=n) (r:=r) (l:=l) j).program) x := by
  apply C.seq
  · apply C.pair
    · apply C.seq (C.free rfl)
      apply L.header_output (q:=n)
      threadOut C
      exact hy
    · apply L.scaled _ j hj
      exact C.free rfl
  · exact C.free rfl

end Laws
end WLMI.ThreadBits
