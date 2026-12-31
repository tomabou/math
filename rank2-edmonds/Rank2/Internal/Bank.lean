import Rank2.Internal.BuildBoard

/-! Subprograms used in a single atom. Their specifications include
both the work budget and the size bound for the actual execution. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Pencil Transfer Surface BoolMM

structure Kit (d m L : ℕ) where
  library : Library d m
  rebuild : Book.Rebuild m L
  avoid : Fast.Avoid d (Radar.size m) Radar.degree
  square : Dense.Product m
  invert : Dense.Inverter m

structure Fee where
  N : ℕ
  bool : ℕ
  B : Polynomial ℕ
  thin : ℕ
  T : ℕ
  avoid : ℕ
  P : Polynomial ℕ
  square : ℕ
  G : ℕ
  invert : ℕ
  U : ℕ

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {z : Fin d → K} {c : Fin m → K}
    {k : Fin m} {T : Ticket m} {s : Names m}
    {E : Kit d m L} {F : Fee}

structure Kit.Valid (E : Kit d m L) (F : Fee) : Prop where
  bool : BoolMM.Correct E.library F.bool F.B
  thin : MM.Valid E.rebuild F.thin F.T
  avoid : Fast.Avoids E.avoid F.avoid F.P
  square : MM.Valid E.square F.square F.G
  invert : Elim.Gauss E.invert F.invert (4*F.N) F.U
  rows : m*2+1 ≤ F.N
  cols : L*2 ≤ F.N
  rich : threshold ≤ d
  grid : 5 < d

def Fee.height (F : Fee) (b : ℕ) :=
  Bridge.Storage.stateH F.N F.G F.U (2*b+3)

namespace Board
variable (hc : Fit g b z k c A C)
include hc

omit [DecidableEq K] in
theorem Fit.rich (he : E.Valid F) : Rich K := Star.rich hc.alphabet.1 he.rich

theorem Fit.limits (he : E.Valid F) : Limits g b (2*b+3) (F.height b) A C c k := by
  have hz {I J : Type} : Small g (2*b+3) (0 : Matrix I J K) := fun _ _ =>
    (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le.trans (by omega)
  have limit {B : Mid m K} (hb : Small g b B) : Bridge.Limit g b (2*b+3) (F.height b) 0 B 0 :=
    Bridge.Storage.limit he.square he.invert he.rows hz
      (fun i j => (hb i j).trans (by omega)) hz (by omega)
  exact ⟨le_rfl,hc.coords,hc.live,limit hc.smallA,limit hc.smallC⟩

end Board
end Rank2.Internal.Star
