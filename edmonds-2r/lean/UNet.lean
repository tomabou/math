import UCore
import NetOps

/-! # Slot arrays implementing the two-dimensional transfer -/
set_option autoImplicit false
namespace SymbolicRank.Uniform

structure Network (I : Type) where
  coeff : Matrix (I × Bool) (I × Bool) Slot
  out : I × Bool → Slot
  inp : I × Bool → Slot

variable {I F : Type} [Field F] [Height F] [DecidableEq I]

structure Tape.Net (s : Tape F) (r : Network I) (p : SymbolicRank.Net I F) (b : ℕ) : Prop where
  coeff : s.Mat r.coeff (netC p) b
  out : s.Vec r.out (netA p) b
  inp : s.Vec r.inp (entryV p.b) b

namespace Tape.Net
variable {s t : Tape F} {r : Network I} {p q : SymbolicRank.Net I F} {b d : ℕ}

theorem use (a : s.Net r p b) (h : s ≤ t) : t.Net r p b :=
  ⟨a.coeff.use h,a.out.use h,a.inp.use h⟩
theorem mono (a : s.Net r p b) (h : b ≤ d) : s.Net r p d :=
  ⟨a.coeff.mono h,a.out.mono h,a.inp.mono h⟩
theorem congr (a : s.Net r p b) (h : p = q) : s.Net r q b := h ▸ a
theorem channel (a : s.Net r p b) (o : Bool) (j : I) (k : Bool) :
    s.Val (if o then r.out (j,k) else r.inp (j,k)) (p.channel o j k) b := by
  cases o
  · exact a.inp (j,k)
  · exact a.out (j,k)
end Tape.Net
end SymbolicRank.Uniform
