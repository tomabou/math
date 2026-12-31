import Rank2.Forest.Install

/-! At the end of a successful update only references are copied.
Each array-producing computation is performed just once. -/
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

variable {z : Code A (Extended s.I (Line m) l)} {i : Code A (Supply e q t)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A v.wire}


def layout (D : Swing e) (r : Link A e d n) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) (z : Code A (Extended s.I (Line m) l))
    (k : Code A (Cup.Pair n D.Z (pivot s l))) (v : Curtain D.Z (pivot s l))
    (o : Code A v.wire) : Registers A (D.lane q t l v) d n where
  grid := r.old.grid
  point := r.center
  held := r.held
  probe := .seq w .fst
  earlier := r.old.earlier
  live := .seq w .snd
  saved := r.former
  main := z
  west := .seq i .fst
  old := r.old.old
  baseR := r.old.baseR
  cache := k
  right := .seq i .snd
  cloth := o

theorem layout_ok (hr : r.Reads g a M) (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V) (hz : Ref g z a U)
    (hk : Ref g k a (Cup.pack D.Z (pivot s l) M.left M.mid)) (ho : Ref g o a x) :
    (layout D r w i z k v o).Reads g a M.z M.y M.left M.mid M.right y.1
      (install M V U x) := by
  have hm := hw.right
  have hh : y.2 = M.right * Matrix.of y.1 := congrArg Prod.snd hD.shaped.column.1
  rw [hh] at hm
  have he := hi.right
  rw [hv.packed] at he
  exact ⟨hr.old.grid,hr.center,hr.held,hw.left,hr.old.earlier,hm,hr.former,hz,hi.left,
    hr.old.old,hr.old.baseR,hk,he,ho⟩

def showLive (D : Swing e) (r : Link A e d n) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) (z : Code A (Extended s.I (Line m) l))
    (k : Code A (Cup.Pair n D.Z (pivot s l))) (v : Curtain D.Z (pivot s l))
    (o : Code A v.wire) : Flow A (Scene.wire (m := m) (p := p) d n) :=
  .send (.run (D.lane q t l v)) (layout D r w i z k v o).store

def LiveAt (f : Rates) (j : Design m n p) (g : Gauge K) (c u h : ℕ)
    (M : Crossing e d n K) (D : Swing e)
    (T : Scene m p) (a : Scene.wire d n T K) :=
  Scene.Passed f j g c u h M T a ∧ T.Y = D.Z ∧
    (∀ l, T = .run l → l.spent = D.spent)

theorem showLive_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (hw : Ref g w a y) (hD : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V)
    (hz : Ref g z a U) (hu : Stretched f j g h M D y l U)
    (hk : Ref g k a (Cup.pack D.Z (pivot s l) M.left M.mid))
    (ho : Ref g o a x) (hx : Curtain.Holds j.single v g x (Matrix.of U) M.mid (f.pivots j h))
    (hb : D.spent ≤ j.block) :
    Arrives g (showLive D r w i z k v o) a (LiveAt f j g c u h M D) 0 0 :=
  Arrives.send (layout_ok hr hw hD hi hv hz hk ho).stored.meets ⟨paid hc hD hv hu hx hb,rfl,fun _ h => by cases h; rfl⟩

end Swing
end Rank2.Forest.Epoch

