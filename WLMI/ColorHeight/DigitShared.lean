import WLMI.ColorHeight.DigitTrialClock

/-! # Reduction of the dense call to the two nontrivial commands

Both subcommands are evaluated at their actual input, including the
unchanged tape in every call to the refiner.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV Layer
open Twin (tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l N t h a b j m : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def startStage (x : Signed K r n) : Stage K r n :=
  (x.1,((0:Wt n),x.2.2.2),origin x.2.1 x.2.2.1)

def nextStage (A : Normalize.Builder K r n m) (x : Stage K r n) : Stage K r n :=
  (x.1,newWeights x.1 x.2.1,beginDigit A (newWeights x.1 x.2.1).1 x.2.2)

def RunAt (C : Machine K) (k t : ℕ)
    (f : Cmd K (Rapid.Raw K r n N l) (Config K r n))
    (x : Stage K r n) (ξ : Bits N l) : Prop :=
  C.safe k (tree f) ((raw C r n N l).repr ((x.2.1.1,ξ),x.2.2)) ∧
    (f.run ((x.2.1.1,ξ),x.2.2)).2 ≤ t

structure Shared (C : Machine K) (k t : ℕ)
    (J : Rapid.Kit K r n N h a l) (M : MM.Shapes) (A : Normalize.Builder K r n m)
    (j : ℕ) (x : Signed K r n) (ξ : Bits N l) : Prop where
  first : RunAt C k t (Rapid.refineCode J M) (startStage x) ξ
  later : ∀ i, i < j →
    let y := ((Rapid.allDigits J M A i).run (x,ξ)).1
    C.safe k (tree (raisedCode A).program) ((stage C r n).repr y) ∧
      RunAt C k t (Rapid.refineCode J M) (nextStage A y) ξ

def sharedClock (r n m t j : ℕ) := (j+1)*(500+r*60+n*250+m+t)

theorem shared_paid (L : Laws C)
    (J : Rapid.Kit K r n N h a l) (eJ : Twin.Records.WLMI.Rapid.Kit C.link J J)
    (M : MM.Shapes) (A : Normalize.Builder K r n m)
    (eA : Twin.Records.WLMI.Normalize.Builder C.link A A)
    (x : Signed K r n) (ξ : Bits N l) (h : Shared C k t J M A j x ξ) :
    Paid C k (sharedClock r n m t j) (signed C r n) (Rapid.allDigits J M A j) x ξ := by
  induction j with
  | zero =>
    have he := paid_digit (Rapid.refineCode J M) (startStage x) h.first.1 h.first.2
    apply (Paid.input L seedCode x (Twin.Proofs.WLMI.Layer.seedCode C.link) (C.free rfl) he).more
    unfold sharedClock
    rw [Nat.one_mul]
    omega
  | succ j ih =>
    have ha := ih ⟨h.first,fun i hi => h.later i (Nat.lt_succ_of_lt hi)⟩
    have hc := h.later j (Nat.lt_succ_self _)
    let y := ((Rapid.allDigits J M A j).run (x,ξ)).1
    have he := paid_digit (Rapid.refineCode J M) (nextStage A y) hc.2.1 hc.2.2
    have hb := Paid.input L (raisedCode A) y (Twin.Proofs.WLMI.Layer.raisedCode C.link A A eA)
      hc.1 he
    apply (Paid.chain L (Twin.Proofs.WLMI.Rapid.allDigits C.link J J eJ M A A eA j) ha hb).more
    unfold sharedClock
    rw [Nat.succ_mul (j+1)]
    omega

end WLMI.ThreadBits.Digits
