import Rank2.OnlineMeso.Join
import Rank2.Online.Descend
import Rank2.Meso.Bound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}


noncomputable def hold : Stage d n p m :=
  .seq .snd (.seq .snd .snd)

noncomputable def laps (q : Stage d n p m) : ℕ → Stage d n p m
  | 0 => hold
  | i+1 => q.chain (laps q i)

theorem laps_floor (hq : AtLeast q (width m)) (hi : 0 < i) :
    AtLeast (laps q i) (width m) := by
  cases i with
  | zero => omega
  | succ i => exact chain_floor hq

@[macro_inline] def holdEC : EC (hold (d:=d) (n:=n) (p:=p) (m:=m)) c 5 :=
  EC.snd.seq (EC.snd.seq EC.snd)

@[macro_inline] def lapsEC (e : EC q c a) (hq : AtLeast q (width m))
    (hc : c+a+1 ≤ C) (i : ℕ) : EC (laps q i) C 5 :=
  Online.descend (P:=fun j => EC (laps q j) C 5)
    (fun _ => holdEC)
    (fun _ more => forward e (more ()) (AtLeast.weaken hq (by unfold width;omega)) hc) i

def Attains (q : Stage d n p m) (i j c : ℕ) (T : ℝ) (P : ℕ[X]) :=
  ∃ w : ℕ, Performs q i j c w P ∧ (w:ℝ) ≤ T

theorem Attains.weaken (h : Attains q i j c X P)
    (hi : u ≤ i) (hj : j ≤ v) (hc : c ≤ t) (ht : X ≤ Y) :
    Attains q u v t Y P := by
  obtain ⟨w,hq,hw⟩ := h
  exact ⟨_,hq.weaken hi hj hc,hw.trans ht⟩

theorem Attains.chain (hq : Attains q i j c X P) (hr : Attains r j k v Y P) :
    Attains (q.chain r) i k (c+v) (X+Y) P := by
  obtain ⟨w,hq,hw⟩ := hq
  obtain ⟨t,hr,ht⟩ := hr
  exact ⟨_,hq.chain hr,by rw [Nat.cast_add];exact add_le_add hw ht⟩

theorem laps_ok (hq : ∀ i : ℕ, Performs q (k+i+1) (k+i) 1 w P) (i : ℕ) :
    Attains (laps q i) i k i ((i:ℝ)*w) P := by
  suffices Attains (laps q i) (k+i) k i ((i:ℝ)*w) P from
    this.weaken (Nat.le_add_left ..) le_rfl le_rfl le_rfl
  induction i with
  | zero =>
    refine ⟨0,?_,by simp⟩
    intro K _ _ g b h z a s x _ _ hx hi
    exact ⟨x,⟨rfl,le_rfl,Nat.zero_le _⟩,hx.mono (Nat.le_add_right ..),hi⟩
  | succ i ih =>
    have hb : Attains q (k+i+1) (k+i) 1 (w:ℝ) P := ⟨_,hq i,le_rfl⟩
    rw [←Nat.add_assoc]
    exact (hb.chain ih).weaken le_rfl le_rfl (by omega) (by push_cast;linarith)

end Rank2.OnlineMeso
