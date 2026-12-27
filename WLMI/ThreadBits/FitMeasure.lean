import WLMI.ThreadBits.FitSample

/-! # An explicit additive bit allowance per trial, from the initialized length table -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {P : Ball.Engine K m n J} {H : Ball.Flags K n J}

def start (n : ℕ) : Twin.Tree := .pair (.atom .copy) (.table n (.atom .one))
def transfer : Twin.Tree := .pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))

theorem measure (L : Laws C) (R : FitLaws C) (hp : Engine C k P) (hh : Buffers.Plain H)
    (i : Fin n) (j b : ℕ) (hk : 4+J+(b+n+(96+j)) ≤ k) (x : V) :
    Provides C k (tree (Ball.measureCode P H i j b).program) x
      (fun z => Lengths n (b+1) z.fst) := by
  induction b with
  | zero =>
    let t := tree (Ball.sampleCode P H i j).program
    let init := tree (Ball.firstCode (K:=K) (m:=m) (n:=n)).program
    change Provides C k (.seq (.seq (start n) t) init) x _
    apply Provides.seq
    · exact ⟨C.free rfl,first R _⟩
    · apply C.seq (C.free rfl)
      apply sample L hp hh i _ hk
      rw [start,C.out_pair]
      exact ones R _ _
  | succ b ih =>
    let t := tree (Ball.sampleCode P H i j).program
    let next := tree (Ball.moreCode (K:=K) (m:=m) (n:=n)).program
    let prev := tree (Ball.measureCode P H i j b).program
    change Provides C k (.seq (.pair (.atom .copy) prev)
      (.seq (.pair (.atom .snd) (.seq transfer t)) next)) x _
    have h := ih (by omega)
    apply Provides.seq _ (C.pair (C.free rfl) h.check)
    apply Provides.seq
    · refine ⟨C.free rfl,more (m:=m) R ?_⟩
      rw [C.out_pair,C.out_snd,C.out_pair]
      exact h.result
    · apply C.pair (C.free rfl)
      apply C.seq (C.free rfl)
      apply sample L hp hh i _ hk
      simp only [transfer,C.out_pair,C.out_seq,C.out_snd,C.out_fst]
      exact h.result


theorem quantile (L : Laws C) (R : FitLaws C) (hp : Engine C k P) (hh : Buffers.Plain H)
    (i : Fin n) (h : 0 < Ball.iterations b J)
    (hk : 4+J+(Ball.iterations b J+n+(96+b)) ≤ k) (x : V) :
    C.safe k (tree (Ball.quantileCode P H i h).program) x :=
  C.seq (C.seq (C.free rfl)
    (measure L R hp hh i b (Ball.iterations b J - 1) (by omega : _ ≤ k) _).check) (C.free rfl)

end WLMI.ThreadBits.Fitting
