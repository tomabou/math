import WLMI.ThreadBits.Polynomial

/-!
# A single charge condition on one call over an arbitrary represented field

It suffices to prove this on local alphabets and tables of bounded common
height. The real weight vector can be arbitrary. Only the sites responsible
for multiplication or inversion need a bound. All individual rational
weights are handled by the general run theorem after this reduction.
-/
noncomputable section
namespace WLMI.ThreadBits
open History Height Epilogue Skin.Final
variable {R : Resources} {K : Type} [Field K] [DecidableEq K] {r n b l k j e M : ℕ}

def SolverBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (h : Domain r n) (hg : Thick r n) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K), Laws C →
    ∀ (s : Flag.Alphabet K (width R.N n)) (x : Input K r (Dummy.size r n))
      (k : ℕ), 2 ≤ k → r ≤ k → Dummy.size r n ≤ k → width R.N n ≤ k → C.g.loss ≤ k →
      Table C.g (Matrix.of x.1) k → Table C.g (Matrix.of x.2.1) k →
      Letters C.g (Flag.letter s) k → Flag.Distinct s →
      ∀ u, Call C (M*k^e) u (Setup.book R h hg) s x

theorem native_call {u j t : ℕ} {F : Uniform.Book r n l b t} {s : Flag.Alphabet ℚ l}
    {z : Input ℚ r n} (h : Call nativeMachine k u F s z) (hk : k ≤ j) :
    Setup.BaseCall j u F s z :=
  Setup.Limited.mono (show Setup.BaseCall k u F s z from h) hk

end WLMI.ThreadBits
