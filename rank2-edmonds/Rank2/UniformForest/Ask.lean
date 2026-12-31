import Rank2.UniformForest.Notice
import Rank2.UniformForest.RoadHit

/-! Turn a projected discrepancy into a constant-size memo and its
physical root, without inspecting a logical memory or membership proof. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}


@[macro_inline] def observe (v : Reader q c b) (x : Row f c k) (hc : max b k+1 ≤ c) :
    Reader (Memory.observer q f).read c (max b k) where
  slot t := by
    rcases t with ⟨i,j⟩|⟨i,j⟩|j
    · exact (v.slot (.core i j)).mono le_rfl (le_max_left ..)
    · exact (v.slot (.terminal i (Board.port false j))).mono le_rfl (le_max_left ..)
    · exact (x j).mono le_rfl (le_max_right ..)
  room := hc

@[macro_inline] def row (r : Ref Y) (hd : Describes D Y) (e : EC u c w)
    (hc : w+2 ≤ c) :
    Row (Memory.predictor u (Y.forest.set r.idx)) c 0 :=
  Eq.mp (congrArg (fun d => Row (Memory.predictor u d) c 0) (funext (r.part hd)))
    (predict e hc (zone D r.root))

@[macro_inline] def collect (r : Ref Y) (hd : Describes D Y) (t : Record m p)
    (v : Reader q c b) (x : Row f c k) (e : EC u c w) (hc : max b k+w+528 ≤ c)
    (j : Line m) :
    FF' ((Forest.Road.hit t.ancestors.read Y.forest.active (Y.forest.tree r.idx)
      (Memory.observer q f) (Memory.predictor u (Y.forest.set r.idx)) (levels m)
      (Y.clue (t.view Y) r.idx j)).bind fun z => Flow.label (⟨r.idx,z⟩ : Y.Note))
      Notice.view c 18 := by

  rw [← source_eq hd t r j]
  exact (Walk.dispatch t.ancestors c (max b k) 0
    ⟨Y.forest.active,Y.forest.set r.idx,Y.forest.tree r.idx,
      Memory.observer q f,Memory.predictor u (Y.forest.set r.idx)⟩
    (observe v x (by omega)) (row r hd e (by omega)) (by omega)
    (zone D r.root) (on D) (r.part hd) hd.live r.root r.ok (source D t r.root j)).bind
      (b':=2) fun z => FF'.label (view:=Notice.view) ⟨r,z⟩

@[macro_inline] def ask (hd : Describes D Y) (t : Record m p)
    (v : Reader q c b) (x : Row f c k) (e : EC u c w) (hc : max b k+w+528 ≤ c)
    (j : Line m) :
    FF' (Y.notice (t.view Y) u q f j) Notice.view c 18 := by
  unfold Memory.notice
  refine FF'.byTag (on D j.1) (by rw [on,hd.live]) (fun hi => ?_) (fun _ => FF'.fail.pad)
  let r := Ref.point (root D j.1) (Y.cover.owner j.1 hi) (node hd j.1 hi)
  have hr : r.idx = Y.cover.owner j.1 hi := Ref.idx_point ..
  dsimp only
  rw [← hr]
  exact collect r hd t v x e hc j

end Queue
end Rank2.UniformForest
