import Rank2.OnlineMerge.Kit
import Rank2.OnlineMerge.Crop

/-! Execute each occurrence of a displacement, paying for all matrix
operations and all copies at that occurrence. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge
variable {n k s c u r N M : ℕ} {B : UniformMM.Config}

abbrev Sq (s c : ℕ) := MM.Product (Block s c) (Block s c) (Block s c)
abbrev Solve (s c : ℕ) := Elim.Solve (Block s c) (Block s c)

@[macro_inline] def displacement {a : Sq s c} {b : Solve s c}
    (x : EC a 256 40) (y : EC b 256 0) (u r : ℕ) :
    EC (displace u r a b) 256 160 := by emit_ec [x,y]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
@[macro_inline] def shifted (p : Kit s c u r)
    (x : EC p.sq 256 40) (w : EC p.wide 256 80)
    (z : EC p.tall 256 40) (y : EC p.sv 256 0) :
    EC (rebase p) 256 1536 := by
  let e : EC (displace u r p.sq p.sv) 256 160 := displacement x y u r
  emit_ec [x,w,z,e]

def moveEC (B : UniformMM.Config) (s c u r N M : ℕ) :
    EC (rebase (kit B s c u r N M)) 256 1536 :=
  shifted (kit B s c u r N M)
    ((Online.Ordinal.tallRun B N M (by apply of_decide_eq_true;rfl)).up
      (by apply of_decide_eq_true;rfl))
    ((Online.Ordinal.wideRun B N M (by apply of_decide_eq_true;rfl)).up
      (by apply of_decide_eq_true;rfl))
    ((Online.Ordinal.tallRun B N M (by apply of_decide_eq_true;rfl)).up
      (by apply of_decide_eq_true;rfl))
    (Online.Ordinal.gauss B N (by apply of_decide_eq_true;rfl))

def rightEC (B : UniformMM.Config) (n k c u r N M : ℕ) :
    EC (rightCode (n:=n) (k:=k) (kit B (n+k) c u r N M)) 256 1664 := by
  emit_ec [@moveEC,@pasteEC,@cropEC]

end Rank2.OnlineMerge
