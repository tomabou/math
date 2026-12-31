import Rank2.OnlineStart.Reserve
import Rank2.OnlineStart.Attach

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

def payment (m : ℕ) := (1+(2*OnlineLocal.price m+20)+1)+(1+4+1+allowance m+1)+1

@[macro_inline] def beginLog (B : Exterior.BerthData m p)
    (h : UniformForest.Reader q 1000000 64) (hl : ∀ i j, EC (L i j) 1000000 64) :
    FF' (EntranceLog.openLog B.view q L) Data.view 1001000 (payment m) := by
  let f := Navigation.forecast B.state.saved.ok h (by decide)
  let g : UniformForest.Reader (A:=Both A (Forecast.Rows m))
      (fun i => .seq .fst (q i)) 1000000 66 :=
    ⟨fun i => EC.fst.seq (h.slot i),by decide⟩
  let a : ∀ i j, EC (Bank.pull (.fst (B:=Forecast.Rows m)) L i j) 1000000 66 :=
    fun i j => EC.fst.seq (hl i j)
  let y : EC (Code.snd (A:=A) (B:=Forecast.Rows m)) 1000000 66 :=
    EC.snd.mono le_rfl (by decide)
  let w := logEC B g y a (by decide)
  let e := OnlineBristle.projectEC B.state.saved.data B.state.saved.ok
    (q:=fun i j => .seq .fst (q (.core i j))) (b:=66)
    (fun i j => g.slot (.core i j)) y (by decide)
  let r := EC.tab (a:=4) (fun i =>
    EC.tab (a:=68) (e i) (show 68+3+1 ≤ 1000000 by decide))
    (show 4+3+1 ≤ 1000000 by decide)
  exact FF'.keep (f.mono (by decide) le_rfl) (attach r w (reserve m))

theorem paid (m : ℕ) : (1+payment m+2)+2050+1 ≤ budget m := by
  have h : OnlineLocal.price m ≤ 512*(m+1) := by
    unfold OnlineLocal.price OnlineLocal.Sparse.levels
    have := Nat.log_le_self 2 (m+1)
    omega
  have hv : m+1 ≤ (m+1)*limit (m+1)^3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by unfold limit;omega) _)
  unfold budget payment allowance
  rw [Nat.mul_assoc 100000000,Nat.mul_assoc 1000000]
  omega

end Rank2.OnlineStart

