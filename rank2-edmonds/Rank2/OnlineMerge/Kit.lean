import Rank2.Merge.Prepare
import Rank2.OnlineMatrix.Skinny

/-! The four matrix procedures supplied to each re-centering use the
same multiplication scheme. Matrix indices use mixed-radix codes. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge
variable {n k s c u r N M : ℕ} {B : UniformMM.Config}

noncomputable def kit (B : UniformMM.Config) (s c u r N M : ℕ) : Kit s c u r :=
  let I := Block s c
  let J := Slot u r
  ⟨Online.Ordinal.vertical B N M I I I,
    Online.Ordinal.horizontal B N M J I I,
    Online.Ordinal.vertical B N M J I I,
    Online.Ordinal.inverse B N I I⟩

end Rank2.OnlineMerge
