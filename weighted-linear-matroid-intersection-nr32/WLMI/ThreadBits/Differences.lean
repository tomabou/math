import WLMI.ThreadBits.WideKit

/-! # Difference vectors used by the three compiled changes of basis -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.Model WLMI.Model.Build WLMI.Skin WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}

/-- The local table in `renewCode`, factored out for the representation lemma. -/
def delta : Build K (fun z : Pack K n r × Vec K n => z.2-z.1.2.2) (1+n*60) := by
  apply Build.limit
  · apply table; simp only [Pi.sub_apply]; chrom
  · omega

def deltaBoard : Build K (fun z : Board K n r × Vec K n => z.2-z.1.beta) (1+n*100) := by
  apply Build.limit
  · apply table
    simp only [Pi.sub_apply,Board.beta]; chrom
  · ring_nf; omega

def deltaPack : Build K (fun z : BaseIn K n r => diffCoef z.1 z.2.1 z.2.2.1)
    (1+n*100) := by
  apply Build.limit
  · unfold diffCoef; apply table; apply branch
    · chrom
    · exact atom .kone
    · chrom
  · norm_num; omega

end WLMI.ThreadBits.Wide
end

mirror_code WLMI.ThreadBits.Wide.delta
mirror_code WLMI.ThreadBits.Wide.deltaBoard
mirror_code WLMI.ThreadBits.Wide.deltaPack
