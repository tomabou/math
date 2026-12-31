import Rank2.Meso.Phase
import Rank2.Assembly.Compose

/-! Composable height budgets for fixed schedules of restarts. No program observes the gap or a numerical rank certificate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

def loss (c b : ℕ) := c*(2*b+7)

def expense (P : ℕ[X]) (c b d m h : ℕ) := P.eval (b+d+m+h+loss c b)

def Performs (q : Stage d n p m) (i j c w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (a : Data n p m K) (s : Support m) (x : Fin m → K),
    Stage.Alphabet g b z → InputBound g b a → Stage.Bounded g h x → Stage.Close a s x i →
    ∃ y : Fin m → K, Meets (q.run (height g) (z,a,s,x)) y w (expense P c b d m h) ∧
      Stage.Bounded g (h + loss c b) y ∧ Stage.Close a s y j

theorem Performs.weaken (hq : Performs q i j c w P) (hi : u ≤ i) (hj : j ≤ v) (hc : c ≤ t) :
    Performs q u v t w P := by
  intro K _ _ g b h z a s x hz ha hx hu
  obtain ⟨y,hy,hb,hj'⟩ := hq K g b h z a s x hz ha hx (hu.trans (Nat.add_le_add_left hi _))
  have he : loss c b ≤ loss t b := Nat.mul_le_mul_right _ hc
  exact ⟨_,hy.weaken le_rfl (eval_mono P (Nat.add_le_add_left he _)),
    hb.mono (Nat.add_le_add_left he _),hj'.trans (Nat.add_le_add_left hj _)⟩

theorem Performs.chain (hq : Performs q i j c w P) (hr : Performs r j k v t P) :
    Performs (q.chain r) i k (c+v) (w+t) P := by
  intro K _ _ g b h z a s x hz ha hx hi
  obtain ⟨y,hy,hb,hj⟩ := hq K g b h z a s x hz ha hx hi
  obtain ⟨u,hu,hh,hk⟩ := hr K g b _ z a s y hz ha hb hj
  have he : loss (c+v) b = loss c b + loss v b := Nat.add_mul ..
  have hv : expense P c b d m h ≤ expense P (c+v) b d m h :=
    eval_mono P (by rw [he];omega)
  have hv' : expense P v b d m (h+loss c b) = expense P (c+v) b d m h := by
    unfold expense
    rw [he]
    simp only [Nat.add_assoc]
  rw [hv'] at hu
  refine ⟨u,?_,by rw [he,← Nat.add_assoc];exact hh,hk⟩
  simp only [Stage.chain,Code.run,Meets,bind_val,bind_work,bind_peak,Run.pure,hy.1,
    add_zero,zero_add,max_self,Nat.zero_max,hu.1,true_and]
  exact ⟨Nat.add_le_add hy.2.1 hu.2.1,max_le (hy.2.2.trans hv) hu.2.2⟩

def Bridge (d n p m i j c : ℕ) (t : ℝ) (P : ℕ[X]) :=
  ∃ q : Stage d n p m, ∃ w : ℕ, Performs q i j c w P ∧ (w:ℝ) ≤ t

theorem Bridge.weaken (h : Bridge d n p m i j c t₁ P)
    (hi : u ≤ i) (hj : j ≤ v) (hc : c ≤ t) (ht : t₁ ≤ t₂) :
    Bridge d n p m u v t t₂ P := by
  obtain ⟨q,w,hq,hw⟩ := h
  exact ⟨_,_,hq.weaken hi hj hc,hw.trans ht⟩

theorem Bridge.chain (h₁ : Bridge d n p m i j c t₁ P) (h₂ : Bridge d n p m j k v t₂ P) :
    Bridge d n p m i k (c+v) (t₁+t₂) P := by
  obtain ⟨q,w,hq,hw⟩ := h₁
  obtain ⟨r,t,hr,ht⟩ := h₂
  exact ⟨_,_,hq.chain hr,by rw [Nat.cast_add];exact add_le_add hw ht⟩

theorem repeat_calls (h : ∀ i : ℕ, Performs q (k+i+1) (k+i) 1 w P) (i : ℕ) :
    Bridge d n p m i k i ((i:ℝ)*w) P := by
  suffices Bridge d n p m (k+i) k i ((i:ℝ)*w) P from
    this.weaken (Nat.le_add_left ..) le_rfl le_rfl le_rfl
  induction i with
  | zero =>
    refine ⟨.seq .snd (.seq .snd .snd),0,?_,by simp⟩
    intro K _ _ g b h z a s x _ _ hx hi
    exact ⟨x,⟨rfl,le_rfl,Nat.zero_le _⟩,hx.mono (Nat.le_add_right ..),hi⟩
  | succ i ih =>
    have hb : Bridge d n p m (k+i+1) (k+i) 1 (w:ℝ) P := ⟨_,_,h i,le_rfl⟩
    rw [← Nat.add_assoc]
    exact (hb.chain ih).weaken le_rfl le_rfl (by omega) (by push_cast;linarith)

end Rank2.Meso
