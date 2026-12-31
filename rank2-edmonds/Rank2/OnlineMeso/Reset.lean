import Rank2.OnlineMeso.Repeat
import Rank2.Meso.Fee
import Rank2.OnlinePivot.Bank
import Rank2.OnlinePivot.Radius

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 10000
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}


namespace Reset
variable (s : Bank Q C G 1 U)

noncomputable def initial (d n p m : ℕ) := enter (s.start (Scale.big Q m)) d n p m
noncomputable def once (F : Phase d n p m) : Stage d n p m :=
  (initial s d n p m).seq F

theorem initial_floor (d n p m : ℕ) : AtLeast (initial s d n p m) (width m) := by
  intro K _ _ h x
  exact pairLast (pairLast (seqLast (evaluation_price (s.startEC (Scale.big Q m))
    n p _))) h x

theorem once_floor (F : Phase d n p m) : AtLeast (once s F) (width m) :=
  seqFirst (initial_floor s d n p m)

@[noinline,nospecialize] def atRadius (d n p m r : ℕ) (hr : r = Scale.radius Q m) :
    EC (initial s d n p m) 1026 600 := by
  have hq : Q ≤ r := hr.symm ▸ Scale.big Q m
  exact (entryEC (s.startEC hq) d n p m).adjust (by subst r;rfl)

def initialEC (d n p m : ℕ) : EC (initial s d n p m) 1090 665 :=
  EC.prepareEq (fun _ => measure Q m) (measure_ok Q m).1
    (measure_ok Q m).2.1 (measure_ok Q m).2.2 (atRadius s d n p m)
    (initial_floor s d n p m)

def meter (c m : ℕ) := c*limit (m+1)
def entrance (c : ℕ) := c+2048
def price (c : ℕ) := entrance c + entrance c + 1

theorem slack (c d t m : ℕ) : meter c m + meter d m + t ≤ meter (c+d+t) m := by
  unfold meter
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right t (by unfold limit;omega)) _

@[macro_inline] def onceEC (e : EC F (meter c m) (meter c m)) :
    EC (once s F) (meter (entrance c) m) (meter (entrance c) m) := by
  have h : meter c m+2048 ≤ meter (entrance c) m := by
    simpa only [meter,Nat.zero_mul,Nat.add_zero,entrance] using slack c 0 2048 m
  exact (((initialEC s d n p m).mono (show 1090 ≤ meter (entrance c) m by omega)
    le_rfl).seq (e.mono (by omega) le_rfl)).mono le_rfl (by omega)

@[macro_inline] def lapsRun (e : EC F (meter c m) (meter c m)) (j : ℕ) :
    EC (laps (once s F) j) (meter (price c) m) 5 :=
  lapsEC (onceEC s e) (once_floor s F) (slack _ _ _ _) j

open Large Pencil Code in
theorem once_ok (hq : PhaseOK F k w P)
    (hH : ∀ b d m h, rebuild G (Scale.radius Q m) b h +
        P.eval (b+2+d+m+h) ≤ H.eval (b+d+m+h)) (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) :
    ∀ i : ℕ, Performs (once s F) (k+i+1) (k+i) 1 (38*Scale.radius Q m^905+w) H := by
  intro i K _ _ g b h z a S x hz ha hx hi
  let r := Scale.radius Q m
  have ho : 4*width m ≤ r^401 :=
    (Scale.length Q m).trans (Nat.pow_le_pow_right (Scale.unit Q m) (by decide))
  have hl : Fintype.card (Fin n) ≤ r^401 := by rw [Fintype.card_fin]; exact hn.trans ho
  have hr : Fintype.card (Fin p) ≤ r^401 := by rw [Fintype.card_fin]; exact hp.trans ho
  have hm : Fintype.card (Line m) ≤ r^401 := by rw [line_size];unfold width at ho;omega
  have hb : b ≤ h+(b+2) := by omega
  have ha' : InputBound g (h+(b+2)) a :=
    ⟨ha.1.mono hb,ha.2.1.mono hb,ha.2.2.mono hb⟩
  obtain ⟨E,hE,h₁⟩ := enter_ok (s.start (Scale.big Q m)) hl hr hm ha'
    (hx.mono (Nat.le_add_right ..)) (by omega) z S
  have hu : b ≤ b+2 := by omega
  have hv : InputBound g (b+2) a :=
    ⟨ha.1.mono hu,ha.2.1.mono hu,ha.2.2.mono hu⟩
  obtain ⟨y,hy,hb',hj⟩ := hq K g (b+2) h z _ _ _ _ _ _ _ (Large.Batch.Meeting.alphabet hz hu)
    (Masking.input hv (by omega) S) hx (reset hE)
  refine ⟨y,(seq_meets h₁ hy).weaken le_rfl ?_,hb'.mono (by unfold loss;omega),either hj hi⟩
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    ((hH b d m h).trans (eval_mono H (Nat.le_add_right ..)))

end Reset

end Rank2.OnlineMeso
