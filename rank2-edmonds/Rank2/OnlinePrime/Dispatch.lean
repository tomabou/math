import Rank2.OnlinePrime.Service

/-! Integer labels are pulled from the executable configuration. No
source program is consulted to obtain a fallback address. -/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
variable {d m : ℕ} {A B : Wire} (s : Tools d m)

@[macro_inline] def dispatchEC {p : Code A (BoolMM.Result m)}
    {q : Fin m → Fin m → Fin m → Code A B} {r : Code A B}
    {u v w : ℕ} (f : EC p budget u) (g : ∀ i j k, EC (q i j k) budget v)
    (h : EC r budget w) (hq : v+64 ≤ budget) (hr : w+64 ≤ budget) :
    EC (dispatch s.input.o p q r) budget (u+1) := by
  change EC (dispatch s.o p q r) _ _
  emit_ec [f,g,h,@EC.scan]

@[macro_inline] def locateEC {z : Cut.SelectV A m} {q : Fin m → Code A B}
    {u v : ℕ} (e : EC z budget u) (g : ∀ i, EC (q i) budget v)
    (h : u+v+64 ≤ budget) : EC (address z q s.input.o) budget v := by
  change EC (address z q s.o) _ _
  emit_ec [e,g,@EC.scan]

def stopEC {A : Wire} : EC (stop s.input.o (A:=A)) budget 16 := by
  change EC (stop s.o) _ _
  emit_ec

end Rank2.OnlinePrime

