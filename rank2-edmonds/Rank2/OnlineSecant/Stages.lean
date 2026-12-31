import Rank2.OnlineSecant.Divide
import Rank2.OnlineSecant.ReadAt

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable [Address I] [Fintype I] {x : Frame m} {D : Halves m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}


@[macro_inline] def landedAt {u : Support m} {r : UniformForest.Road m}
    {q : Desk A m (Channel p) Unit (count u)}
    (a : Station q c t) (h : r.Fits u) (hc : t+64 ≤ c) :
    Station q.landed c (t+4) :=
  Guard.call (P:=fun q : Desk A m (Channel p) Unit (count u) =>
    Station q c t → Station q.landed c (t+4))
    (atCount (W:=fun i => ∀ q : Guard (Desk A m (Channel p) Unit i),
      Station q.spec c t → Station q.spec.landed c (t+4)) h
      (fun i q a => a.landed hc)) q a

@[macro_inline] def startAt (a : Station Q c t) :
    Station (original G Q) c (t+8) :=
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  (((a.before (Couple m)).before H).before H).mono le_rfl (by omega)

@[macro_inline] def centerAt (a : Station Q c t) (h : Valid x σ G) (hc : 256+2*t ≤ c) :
    Station (near G Q) c (t+8) :=
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  (landedAt (a.before (Couple m)) h.road (by omega)).before H

@[macro_inline] def lastAt (a : Station Q c t) (h : Valid x σ G) (hc : 256+2*t ≤ c) :
    Station (far G Q) c (t+8) :=
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  landedAt ((a.before (Couple m)).before H) h.road (by omega)

@[macro_inline] def carried (z : EC Z c t) (p : ℕ) :
    EC (Secant.carry G (Channel p) Z) c (t+8) :=
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  ((EC.fst (B:=H)).seq ((EC.fst (B:=H)).seq ((EC.fst (B:=Couple m)).seq z))).up (by omega)

def project (σ : I ↪ Fin m) (b : Support m) (i : I) := b (σ i)

def winners (v : Readout m) (i : Fin m) := (v.get i).isSome

@[macro_inline] def descendFF (f : Runner E c) (z : EC Z c t)
    (y : Channel p) (a : Station Q c t) (b : Station R c t)
    (h : Valid x σ G) (hd : Sections D G)
    (ht : 8 ≤ t) (hc : 5000+2*t ≤ c) :
    FF' (Secant.descend E Z G y Q R) (project σ) (c+1) (1900000*m+20000+6*t) := by
  let H := (Both (Point m) (Both (Mat (Line m) (Line (count G.area)))
    (Both (Mat (Line m) (Line (count G.area))) (Mat (Line (count G.area)) (Palette.East m (Channel p))))))
  have ma := (marking y a b h.exact x.span h.area ht (by omega)).play
  have u := (a.before (Couple m)).moveAt h.road (EC.snd.seq EC.fst) f (by omega)
  have v := ((b.before (Couple m)).before H).moveAt h.road
    ((EC.fst (B:=H)).seq (EC.snd.seq EC.snd)) f (by omega)
  have w := (readAt (A:=(Both (Both (Both A (Couple m)) H) H)) y (startAt a) (centerAt a h (by omega)) h.exact (by omega) (by omega))
  dsimp only [Secant.descend]
  refine FF'.pad ((ma.mono (Nat.le_succ _) le_rfl).bind
    (b':=1800000*m+800+3*t+(8260+(t+2))+(8260+(t+2+2))+m*3+20) ?_) (by omega)
  intro e
  refine FF'.pad (FF'.keep (divideEC f z y a b h hd e ht (by omega))
    (FF'.keep (B:=H) (u.mono (Nat.le_succ _) le_rfl)
      (FF'.keep (B:=H) (v.mono (Nat.le_succ _) le_rfl)
        ((w.mono (Nat.le_succ _) le_rfl).bind (b':=2) ?_)))) (by omega)
  intro w'
  exact FF'.label (A:=(Both (Both (Both A (Couple m)) H) H)) (view:=project σ) (winners w')

end Rank2.OnlineSecant

