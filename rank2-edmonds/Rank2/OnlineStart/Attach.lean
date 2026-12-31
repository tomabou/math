import Rank2.Forest.EntranceStart
import Rank2.UniformForest.Prepay
import Rank2.UniformForest.Retain
import Rank2.UniformForest.Located

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

variable {e : Bank A (Line m) (Line m)} {s : Select A I}
    {α : Type} {view : α → I}

theorem base_floor (e : Bank A (Line m) (Line m))
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (y : A K) :
    m*m ≤ ((Code.pair .arg (.matrix e)).run h y).work := by
  have hn : m*m ≤ ∑ _i : Line m, ∑ _j : Line m, (1 : ℕ) := by
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Line,Fintype.card_prod,
      Fintype.card_fin,mul_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [Code.matrix,Code.run,Run.bind_work,Run.tab,Run.pure]
  simp only [zero_add,add_zero]
  refine hn.trans (Finset.sum_le_sum ?_)
  intro i _
  refine (Finset.sum_le_sum ?_).trans (Nat.le_add_right _ 2)
  intro j _
  omega

@[macro_inline] def attach (r : EC (.matrix e) c b) (z : FF' s view c a)
    (h : a+12 ≤ u*(m*m)+v) :
    FF' (EntranceLog.stage (.matrix e) s) view (c+u) (1+b+1+v+1) := by
  let g := ((FF'.after (EC.fst (B:=Mat (Line m) (Line m))) z).save EC.snd).bind
    (q:=fun i => Flow.send (V:=fun _ : I => Mat (Line m) (Line m)) i .fst)
    (fun i => FF'.send (view:=view) i EC.fst)
  refine FF'.prepaid (EC.arg.pair r) g ?_
  intro K _ _ h' y
  have hf := Nat.mul_le_mul_left u (base_floor e h' y)
  omega

end Rank2.OnlineStart

