import WLMI.ThreadBits.RuntimeBase

/-! # Number and digit invariants on the two rational routes -/
noncomputable section
namespace WLMI.ThreadBits
open History Height Epilogue WLMI.Uniform
variable {R : Resources} {r n b d k j e M : ℕ}

theorem ClosedBound.base (h : ClosedBound R M e)
    (hr : Domain r n) (hg : Thick r n) (x : Input ℚ r (Dummy.size r n))
    (hf : Fits r (Dummy.size r n) b d (width R.N n) k)
    (ha : Table rational (Matrix.of x.1) b) (hb : Table rational (Matrix.of x.2.1) b)
    (hu : M*k^e ≤ j) (s : Flag.Alphabet ℚ (width R.N n))
    (hs : Letters rational (Flag.letter s) k) (hh : Flag.Distinct s) (u : ℕ) :
    Setup.BaseCall j u (Setup.book R hr hg) s x :=
  native_call (h hr hg nativeMachine Indexing.directNumbers s x k
    (Digits.Machinery.base R.q k) hf.pos hf.rows hf.cols hf.width
    (Nat.zero_le _) (more_table ha hf.bits) (more_table hb hf.bits) hs hh u) hu

theorem ClosedBound.firstTwo (h : ClosedBound R M e)
    (hr : Domain r n) (hg : Thick r n) (x : Input ℚ r (Dummy.size r n))
    (hf : Fits r (Dummy.size r n) b d (width R.N n) k)
    (ha : Table rational (Matrix.of x.1) b) (hb : Table rational (Matrix.of x.2.1) b)
    (hk : k ≤ j) (hu : M*k^e ≤ j) (u : ℕ) :
    (∀ a, Setup.Limited j u (byRadix (Setup.book R hr hg))
      (.prod (Twin.inputValue x) ((Twin.same (A:=Unit)).repr a))) ∧
    ∀ a, Setup.Limited j u (byMix (Setup.book R hr hg))
      (.prod (Twin.inputValue x) ((Setup.mixLink r (Dummy.size r n)).repr a)) := by
  constructor
  · intro a
    exact Setup.radix_ready a (h.base hr hg x hf ha hb hu _
      (more_letters (Letters.radix _) hf.width) (Flag.Room.of_char_zero (K:=ℚ) _).distinct u)
  intro a
  exact Setup.mix_ready a ha hb (hf.mask.trans hk)
    (h.base hr hg x hf ha hb hu _ (more_letters (masked_letters ha hb a _) hf.letters) (Rational.random_ok x a _) u)

end WLMI.ThreadBits
