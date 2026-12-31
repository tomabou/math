import Rank2.Forest.CoverMain

/-! The invariant for the next live interval. Keeping source rows
bounded avoids compounding heights through successive normalizations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {y : Expansion.Columns m p K}

namespace Swing
variable {D : Swing e} {w : Code A (Expansion.Columns m p)}
    {l : Thin.Choice (Line m)} {U : Extended s.I (Line m) l K}

variable {v : Curtain D.Z (pivot s l)} {x : v.wire K}


def lane (D : Swing e) (q t : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (v : Curtain D.Z (pivot s l)) : Lane m p where
  origin := s.origin
  berth := D.berth
  book := s.book
  tracks := D.tracks
  spent := D.spent
  delay := s.delay+e.size
  I := SpaceIndex s l
  J := Second e q t
  e := pivot s l
  r := finalMap e q t
  cover := v

def install (M : Crossing e d n K) (V : Supply e q t K)
    (U : Extended s.I (Line m) l K) (x : v.wire K) :
    Spool (D.lane q t l v) n K where
  held := M.held
  C₀ := M.spool.C₀
  R₀ := M.spool.R₀
  u := M.earlier
  U := Matrix.of U
  W := Matrix.of V.1
  cloth := x

theorem fits (hc : M.Correct f j g c u h) (hv : Supplied f j g h M D.H q t V)
    (hu : Stretched f j g h M D y l U) (hb : D.spent ≤ j.block)
    (v : Curtain D.Z (pivot s l)) :
    (D.lane q t l v).Fits j.block :=
  ⟨hb,(Nat.add_le_add hc.start.fits.held
    (show e.size ≤ e.usage D.Z by unfold Departure.usage;omega)),
    hu.space hc,hv.bound.trans D.extra⟩

theorem sits (hc : M.Correct f j g c u h) (hD : D.Valid g c M y)
    (hv : Supplied f j g h M D.H q t V) (hu : Stretched f j g h M D y l U)
    (hx : Curtain.Holds j.single v g x (Matrix.of U) M.mid (f.pivots j h))
    (hb : D.spent ≤ j.block) :
    Sitting f j (D.lane q t l v) g c u h M.z M.y M.left M.mid M.right y.1
      (install M V U x) := by
  have ht := hc.start.good
  exact ⟨hc.profile,fits hc hv hu hb v,(hD.paid hc).safe,hc.motion.base,
    reserved hD hc hu,hv.stable,hv.normal,ht.earlier,ht.right,ht.probe,hu.source,hv.source,hx⟩

theorem paid (hc : M.Correct f j g c u h) (hD : D.Valid g c M y)
    (hv : Supplied f j g h M D.H q t V) (hu : Stretched f j g h M D y l U)
    (hx : Curtain.Holds j.single v g x (Matrix.of U) M.mid (f.pivots j h))
    (hb : D.spent ≤ j.block) :
    Scene.Passed f j g c u h M (.run (D.lane q t l v))
      (pack (D.lane q t l v) M.z M.y M.left M.mid M.right y.1 (install M V U x)) := by
  have hp := hD.paid hc
  exact ⟨⟨hp.inside,hp.decreases,hp.size,Nat.add_le_add_left (Departure.charge hc hp.size) _⟩,
    _,_,sits hc hD hv hu hx hb,rfl⟩

end Swing
end Rank2.Forest.Epoch

