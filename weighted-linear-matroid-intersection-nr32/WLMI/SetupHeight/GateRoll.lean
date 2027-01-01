import WLMI.SetupHeight.GateMachine
import WLMI.SetupHeight.ThreadPass
import WLMI.SetupHeight.ThreadCall
import WLMI.SetupHeight.Equation

/-! # The actual roll branch, including a candidate cut off inside any scalar probe -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height WLMI.WeightBits
open WLMI.Twin (tree inputValue input_repr)
open WLMI.PivotBits.TraceCheck
open WLMI.Uniform WLMI.Scalar WLMI.ThreadBits
open WLMI.Setup (Limited)
variable {m n r d k j u l b t : ℕ} {E : Type} [Field E] [Algebra ℚ E]

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem transfer {X Y X' Y' : Type} {p : LV.Jet ℚ X Y} {q : LV.Jet ℚ X' Y'}
    {I : Twin.Link X X'} {J : Twin.Link Y Y'} {x : V}
    (h : Twin.Joint TallBits.eqQ I J p q) (hp : Limited k u p x) :
    Limited k u q x := by
  unfold Limited
  rw [← h.tape.same,← h.body.same]
  exact hp

variable [NeZero d] {F : Book r n l b t} {Q : MM.Square} (A B : Tab ℚ r m)
    (z : Input ℚ r n) (a : Roll d) (p : Generator ℚ E (ticket d a))

theorem passed (hl : l ≤ d) (hh : d ≤ 2*l)
    (h : Call (machine p Q A B (fits_rate Q hh)) k u F
      (letters p.b hl) (convertInput (inclusion p.b) z)) :
    Limited (fee Q d (matrixBits A B) k) u
      (Twin.pass (A:=FieldVec p.b) (dynamic (engine Q (NeZero.pos d))) (Scalar.rate Q l)
        (F.call (K:=FieldVec p.b)))
      (.prod ((Twin.pair (Twin.vec (Fin l) (vector d)) (inRel r n (vector d))).repr
        (record d l z)) (matrix (companion ℚ (ticket d a)))) := by
  rw [p.record_eq hl z]
  exact interrupted (checks p Q A B (fits_rate Q hh)) _ _ h

theorem roll_ready (hl : l ≤ d) (hh : d ≤ 2*l)
    (ha : Table rational (Matrix.of z.1) j) (hb : Table rational (Matrix.of z.2.1) j)
    (hj : 2 ≤ j) (hk : fee Q d (matrixBits A B) k ≤ j)
    (h : Call (machine p Q A B (fits_rate Q hh)) k u F
      (letters p.b hl) (convertInput (inclusion p.b) z)) :
    Limited j u (rollTrial F Q (NeZero.pos d)) (.prod (inputValue z) ((rollRel d).repr a)) := by
  let f := (inferInstance : Field (FieldVec p.b))
  let e := (inferInstance : DecidableEq (FieldVec p.b))
  apply transfer (roll_paired F Q (NeZero.pos d) TallBits.eqQ f e
    (shell ℚ (NeZero.pos d)).scalar (shell ℚ (NeZero.pos d)).zeroTest)
  rw [← input_repr]
  apply Setup.limited_typed
    (I:=Twin.pair (Twin.inputLink ℚ r n) (rollRel d))
    (J:=Twin.pair (Twin.pair (Twin.vec (Fin l) (vector d)) (inRel r n (vector d))) (TallBits.matLink d d))
    (Twin.pass (A:=FieldVec p.b) (dynamic (engine Q (NeZero.pos d))) (Scalar.rate Q l)
      (F.call (K:=FieldVec p.b))) (prepareCode d l)
    (Twin.Proofs.WLMI.Uniform.prepareCode TallBits.eqQ d l) (z,a)
  · exact Setup.prepare_bound d l z a ha hb hj
  exact Setup.SafeShape.mono (passed A B z a p hl hh h) hk

end WLMI.GateBits
end
