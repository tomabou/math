import Rank2.OnlineLocal.Guard
import Rank2.OnlineLocal.Compose
import Rank2.Auto.Emit
import Rank2.Reach.Sample

/-! Build the bordered problem with the explicit direct numbering of
coordinates and the final row. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach
variable {m d c a : ℕ}

def constant (m : ℕ) : EC (constantCode m) 128 2 := by
  unfold constantCode Code.matrix
  refine EC.tab (a:=2) (fun i => EC.tab (a:=1) (fun j => ?_) ?_) ?_
  · rw [show index m = border m from rfl]
    dsimp only
    refine EC.control ?_
    split <;> emit_ec
  all_goals rw [Auto.feeFin];decide

def up (m : ℕ) : EC (upCode m) 128 2 := by
  unfold upCode Code.matrix
  refine EC.tab (a:=2) (fun i => EC.tab (a:=2) (fun j =>
    EC.tab (a:=1) (fun r => ?_) ?_) ?_) ?_
  · rw [show index m = border m from rfl]
    dsimp only
    refine EC.control ?_
    split <;> emit_ec
  all_goals rw [Auto.feeFin];decide

def down (m : ℕ) : EC (downCode m) 128 2 := by
  unfold downCode Code.matrix
  refine EC.tab (a:=2) (fun i => EC.tab (a:=2) (fun j =>
    EC.tab (a:=1) (fun r => ?_) ?_) ?_) ?_
  · rw [show index m = border m from rfl]
    dsimp only
    refine EC.control ?_
    split <;> emit_ec
  all_goals rw [Auto.feeFin];decide

def pack (m : ℕ) : EC (packCode m) 128 8 :=
  (constant m).pair ((up m).pair (down m))

def zero (m : ℕ) (W : Wire) : EC (origin m W) 128 2 := by emit_ec

def start (d m : ℕ) : EC (beginCode d m) 128 10 := by emit_ec

@[macro_inline] def queryAt {p : Core d m} (e : EC p c a) (h : 128 ≤ c) :
    EC (query p) c (a+28) := by
  let s := (pack m).mono h le_rfl
  let t := (start d m).mono h le_rfl
  let r := (EC.pair EC.fst (EC.seq EC.snd s)).seq (EC.pair .arg (t.seq e))
  exact r.pad (by omega)

def diagonal (m : ℕ) : EC (diag m) 128 4 := by
  unfold diag Code.matrix
  refine EC.tab (a:=4) (fun i => EC.tab (a:=1) (fun j => ?_) ?_) ?_
  · dsimp only
    emit_ec
  all_goals rw [show Listing.fee (Line m) = 3 from rfl];decide

def packed (d m : ℕ) : EC (blocks d m) 128 16 := by emit_ec

end Rank2.OnlineLocal.Border
