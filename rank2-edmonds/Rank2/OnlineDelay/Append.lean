import Rank2.Meso.Append
import Rank2.Auto.Emit

/-! The changes are two concatenations along the short axis,
selected by one finite index comparison per copied cell. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online Meso Meso.Delay
variable {I : Type} [Address I] [Listing I] [Fintype I]
  {W : Wire} {a s : ℕ}

@[macro_inline] def stackColsEC {x : Code W (Mat I (Line a))}
    {y : Code W (Mat I (Line s))} (u : EC x 4096 16) (v : EC y 4096 16)
    (h : Listing.fee I ≤ 4) : EC (stackCols x y) 4096 5 := by
  unfold stackCols Code.matrix
  refine (EC.tab (a:=4) (fun i => EC.tab (a:=1) (fun j => ?_) ?_) ?_).up (by omega)
  · rcases j with ⟨j,z⟩
    dsimp
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ((u.atIdx i).atIdx _).control
    | right j =>
      rw [Fin.append_right]
      exact ((v.atIdx i).atIdx _).control
  · rw [show Listing.fee (Line (a+s)) = 3 from rfl];omega
  omega

@[macro_inline] def stackRowsEC {x : Code W (Mat (Line a) I)}
    {y : Code W (Mat (Line s) I)} (u : EC x 4096 16) (v : EC y 4096 16)
    (h : Listing.fee I ≤ 4) : EC (stackRows x y) 4096 4 := by
  unfold stackRows Code.matrix
  refine EC.tab (a:=Listing.fee I+1) (fun i => EC.tab (a:=1) (fun j => ?_) ?_) ?_
  · rcases i with ⟨i,z⟩
    dsimp
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ((u.atIdx _).atIdx j).control
    | right i =>
      rw [Fin.append_right]
      exact ((v.atIdx _).atIdx j).control
  · omega
  rw [show Listing.fee (Line (a+s)) = 3 from rfl];omega

def appendEC (m n p a s : ℕ) : EC (Delay.append m n p a s) 4096 128 := by
  unfold Delay.append
  refine EC.up (a:=3+(5+(5+(4+4+1)+1)+1)+1) ?_ (by decide)
  refine EC.pair (.seq .fst .fst) (.pair (stackColsEC ?_ ?_ ?_)
    (.pair (stackColsEC ?_ ?_ ?_) (.pair (stackRowsEC ?_ ?_ ?_) (stackRowsEC ?_ ?_ ?_))))
  all_goals first | emit_ec | simp [Online.Auto.feeFin,Online.Auto.feeProd]

end Rank2.OnlineDelay
