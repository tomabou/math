import Rank2.OnlineLocal.Must
import Rank2.OnlineLocal.Index
import Rank2.Auto.Emit
import Rank2.Catch.Find

/-! Inspecting one interval of the functional graph. Reading the
endpoints, combining the coefficients along the interval and choosing
the corresponding label all execute as metered programs. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Local.Chase Local.Chase.Paid Large Peel
variable {m n c a : ℕ} {W : Wire}

def vertexAt (W : Wire) (m k : ℕ) : EC (vertex (W:=W) (m:=m) k) 256 40 := by
  refine (EC.charge (Run.step () 16) (show Charge _ 16 from ⟨le_rfl,rfl⟩)
    (?_ : EC _ 256 20)).pad
  unfold vertex
  dsimp only
  split <;> emit_ec

def rowAt (W : Wire) (m k : ℕ) : EC (row (W:=W) (m:=m) k) 256 40 := by
  refine (EC.charge (Run.step () 16) (show Charge _ 16 from ⟨le_rfl,rfl⟩)
    (?_ : EC _ 256 20)).pad
  unfold row
  dsimp only
  split <;> emit_ec

def turnAt (W : Wire) (m k : ℕ) : EC (turn (W:=W) (m:=m) k) 256 0 := by
  emit_ec [vertexAt,rowAt]

def factor (W : Wire) (m k : ℕ) : (n : ℕ) → EC (product (W:=W) (m:=m) k n) 256 0
  | 0 => .lit true
  | n+1 => .mul (factor W m k n) (turnAt W m (k+n))

theorem has_label (e : Line m) (p : Code W (Machine.Vertex (2*m))) :
    Must (label e p) (depth m) :=
  ((Must.lookup (.toNat p) (depth m) 0).map (State.addr (encode m e))).map (encode m).symm

@[macro_inline] def lineLabel (e : Line m) {p : Code W (Machine.Vertex (2*m))}
    (f : EC p 256 40) : EF (label e p) 384 0 :=
  let a : EF (Dispatch.index (encode m e) (depth m) p) 256 (18*(width (2*m)+1)+2+1) :=
    (dispatch f.toNat (by decide) (2*m)).map (out:=id) (State.addr (number m e)) (fun _ => rfl)
  let b : EF (label e p) 256 (18*(width (2*m)+1)+2+1+1) :=
    a.map (out:=id) (number m).symm (fun _ => rfl)
  b.transfer (has_label _ _).pays (by decide) (by rw [width_eq];unfold depth;omega)

end Rank2.OnlineLocal.PeelRun
