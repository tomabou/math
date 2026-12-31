import Rank2.OnlineLocal.Projection
import Rank2.OnlineLocal.Locate
import Rank2.OnlineLocal.Assemble
import Rank2.Reduce.Speed

/-! Three explicit matrix subroutines implement the change of
centre and reconstruction of a projector basis. All are generated
from the same rectangular multiplication configuration. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.StationRun
open Online Local Local.Square UniformMM Forest
variable {m p d : ℕ}

noncomputable def frame (B : Config) (m p : ℕ) : Frame m p :=
  ⟨⟨Ordinal.product B (Reach.dim m) (Line m) (Line m) (Line m),
    Ordinal.inverse B (Reach.dim m) (Line m) (Line m)⟩,
   Ordinal.product B (Reach.dim m) (Line m) (Fin p) (Line m)⟩

def product (B : Config) (m p : ℕ) : EC (frame B m p).mul 2048 0 :=
  Ordinal.mul B (Reach.dim m) (I:=Line m) (J:=Line m) (T:=Line m)
    (by rw [show Listing.fee (Line m)=3 from rfl];decide)

def right (B : Config) (m p : ℕ) : EC (frame B m p).applyR 2048 0 :=
  Ordinal.mul B (Reach.dim m) (I:=Line m) (J:=Fin p) (T:=Line m)
    (by rw [show Listing.fee (Line m)=3 from rfl,Auto.feeFin];decide)

def solve (B : Config) (m p : ℕ) : EC (frame B m p).elim 2048 0 :=
  Ordinal.gauss B (Reach.dim m) (I:=Line m) (J:=Line m)
    (by rw [show Listing.fee (Line m)=3 from rfl];decide)

def shift (B : Config) (m p : ℕ) : EC (Square.shift (frame B m p).toKit) 2048 64 := by
  emit_ec [product,solve]

def back (B : Config) (m p : ℕ) : EC (Square.back (frame B m p).toKit) 2048 128 := by
  emit_ec [product,shift]

def generate (B : Config) (m p : ℕ) : EC (Square.generate (frame B m p).toKit) 2048 320 := by
  emit_ec [product,solve,back]

def change (B : Config) (m p : ℕ) : EC (Square.change (frame B m p)) 2048 320 := by
  emit_ec [product,right,shift]

end Rank2.OnlineLocal.StationRun
