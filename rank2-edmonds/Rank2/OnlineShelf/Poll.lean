import Rank2.OnlineShelf.Load
import Rank2.OnlineShelf.Equip

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.OnlineShelf
open Online Online.Ordinal
open Forest Forest.Bristle Forest.Space Meso.Delay Code Run Internal Polynomial Forest.Thin
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
open scoped Classical
variable {p : ℕ} {Y : Memory m p}

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k n c h b d w H a h' t W u V B : ℕ} {ε D : ℝ} {P : ℕ[X]}
    {Y O : Memory m p} {e : I → Line m}
    {g : Gauge K} {U : Matrix I (Line m) K}
    {L : Matrix (Fin n) (Line m) K} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {q : Handler m n p a} {x : Held m n p a K}
    {A : Wire} {z : A K} {M : Code A (Held m n p a)} {s : Sight A Y}
    {F : Matrix J (Line m) K} {v v₀ : Probe p K} {f : Tracks O Y} {o : Archive O}
    {y : Bank A (Line m) Unit} {l : Bank A (Line m) I} {r : Select A (Bristle.Index Y)}

def pollOn (q : Handler m n p a) (M : Code A (Held m n p a)) (s : Sight A Y)
    (f : Tracks O Y) (o : Archive O) (e : I → Line m)
    (y : Bank A (Line m) Unit) (l : Bank A (Line m) I) (r : Select A (Bristle.Index Y))
    (S : Finset Y.nodes) : Select A (Ballot Y) :=
  r.bind fun (j : Bristle.Index Y) =>
    append (M.seq (collect q j S)) (Reserve.pollOn f o (s.pull .fst) e
      (Bank.pull .fst y) (Bank.pull .fst l)
      (shelves j S (.snd (A:=A)) (.seq .fst s.rows)) S)

def poll (q : Handler m n p a) (M : Code A (Held m n p a)) (s : Sight A Y)
    (f : Tracks O Y) (o : Archive O) (e : I → Line m)
    (y : Bank A (Line m) Unit) (l : Bank A (Line m) I) (r : Select A (Bristle.Index Y))
    (k : ℕ) : Select A (Ballot Y) :=
  pollOn q M s f o e y l r (Ballot.targets Y k)

theorem polled (he : 0 < ε) (hd : 0 < D)
    (hq : Serves q g t h' c b d w D ε P H x L C R)
    (hm : Meets (M.run (height g) z) x 0 0)
    (hr : Reserve f o C₀ R₀ C R v v₀ F U e)
    (hs : s.Ready g z C R v v₀ W h)
    (hy : Delivers g y z (R*v) 20 (4*h+7))
    (hl : Delivers g l z ((C*Y.forest.Q C (R*v)).submatrix id e) 20 (4*h+7))
    (hj : Selects g r z (Certified Y k e U) u B) :
    Selects g (poll q M s f o e y l r k) z (fun i => i.Valid k C R v v₀)
      (Bristle.work D ε m b k u W (Fintype.card I)) (Bristle.peak h B h') := by
  unfold poll pollOn Bristle.work Bristle.peak
  refine hj.bind ?_
  intro j hj
  have hp := seq_meets hm (collected he hd hq hr.reduced hj)
  rw [zero_add,max_eq_right (Nat.zero_le _)] at hp
  let X := array C j (Ballot.targets Y k)
  have ha : Meets ((Code.fst (A:=A) (B:=Cells Y j (Ballot.targets Y k))).run (height g) (z,X))
      z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd (A:=A) (B:=Cells Y j (Ballot.targets Y k))).run (height g) (z,X))
      X 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (appended hp ?_).weaken (Nat.le_add_left ..) le_rfl
  exact hr.polled (hs.pull ha) (hy.before X) (hl.before X)
    (equipped hj hb hs.mid.small hs.prepared.valid (hs.pull ha).table)

end Rank2.OnlineShelf

