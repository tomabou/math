import Rank2.Forest.BristleSheet
import Rank2.Forest.Viewpoint

/-! Direct realization of the medium-size pass. Its static labels
record all violations of the second table and the checked rows of
the third table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Code Run Polynomial Thin Internal Space Meso.Delay
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k n c h b d w H a h' t W u V B : ℕ} {ε D : ℝ} {P : ℕ[X]}
    {Y O : Memory m p} {e : I → Line m}
    {g : Gauge K} {U : Matrix I (Line m) K}
    {L : Matrix (Fin n) (Line m) K} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {q : Handler m n p a} {x : Held m n p a K}
    {A : Wire} {z : A K} {M : Code A (Held m n p a)} {s : Sight A Y}
    {F : Matrix J (Line m) K} {v v₀ : Probe p K} {f : Tracks O Y} {o : Archive O}
    {y : Bank A (Line m) Unit} {l : Bank A (Line m) I} {r : Select A (Index Y)}

def pollOn (q : Handler m n p a) (M : Code A (Held m n p a)) (s : Sight A Y)
    (f : Tracks O Y) (o : Archive O) (e : I → Line m)
    (y : Bank A (Line m) Unit) (l : Bank A (Line m) I) (r : Select A (Index Y))
    (S : Finset Y.nodes) : Select A (Ballot Y) :=
  r.bind fun (j : Index Y) =>
  (prepare j).bind fun W =>
    Flow.survey (V := fun a : Catalog W => a.wire) (Flow.after M (load q W S)) fun (c : Catalog W) =>
      Reserve.pollOn f o (s.pull .fst) e (Bank.pull .fst y) (Bank.pull .fst l)
        (packedShelves j W c (Code.snd (A := A) (B := c.wire)) (.seq .fst s.rows)) S

def poll (q : Handler m n p a) (M : Code A (Held m n p a)) (s : Sight A Y)
    (f : Tracks O Y) (o : Archive O) (e : I → Line m)
    (y : Bank A (Line m) Unit) (l : Bank A (Line m) I) (r : Select A (Index Y))
    (k : ℕ) : Select A (Ballot Y) :=
  pollOn q M s f o e y l r (Ballot.targets Y k)

def work (D ε : ℝ) (m b k u W V : ℕ) :=
  u + (ColumnSheet.price m V + (5*m*rate D ε b k + Reserve.pollCost m W 20 V))

def peak (h B h' : ℕ) :=
  max B (max (h'+2) (Reserve.pollPeak h (4*h+7)))

theorem polled (he : 0 < ε) (hd : 0 < D)
    (hq : Serves q g t h' c b d w D ε P H x L C R)
    (hm : Meets (M.run (height g) z) x 0 0)
    (hr : Reserve f o C₀ R₀ C R v v₀ F U e)
    (hs : s.Ready g z C R v v₀ W h)
    (hy : Delivers g y z (R*v) 20 (4*h+7))
    (hl : Delivers g l z ((C*Y.forest.Q C (R*v)).submatrix id e) 20 (4*h+7))
    (hj : Selects g r z (Certified Y k e U) u B) :
    Selects g (poll q M s f o e y l r k) z (fun i => i.Valid k C R v v₀)
      (work D ε m b k u W (Fintype.card I)) (peak h B h') := by
  unfold poll pollOn work peak
  refine hj.bind ?_
  intro j hj
  refine ((prepared g z hj).bind (b:=max (h'+2) (Reserve.pollPeak h (4*h+7))) ?_).weaken
    le_rfl (max_le (Nat.zero_le _) le_rfl)
  rintro _ rfl
  have hp := Arrives.after hm (read_all he hd hq hr.reduced hj)
  rw [zero_add,max_eq_right (Nat.zero_le _)] at hp
  refine hp.survey ?_
  intro a T hT
  have ha : Meets ((Code.fst (A := A) (B := a.wire)).run (height g) (z,T)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd (A := A) (B := a.wire)).run (height g) (z,T)) T 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact hr.polled (hs.pull ha) (hy.before T) (hl.before T)
    (equips hj hT hb hs.mid.small hs.prepared.valid (hs.pull ha).table)

end Rank2.Forest.Bristle

