import Rank2.OnlineExtension.Recovery
import Rank2.OnlineExtension.Storage
import Rank2.Assembly.Theorem

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open UniformDense (fill fill_ok fillW Post)

/-- Return an ordinary mask, with all entries copied before returning.
The closure over the vector performs a single array access. -/
def decode (m : ℕ) (x : ℕ × Store (Fin m) Bool) : Run (ℕ × Support m) :=
  let t := fill x.2.read
  ⟨(x.1,t.val.get),t.work+16,t.peak⟩

theorem decode_ok {N : ℕ} {x : Storage (Reply m) K} {y : Reply m K}
    (hx : Rep N (Reply m) x y) :
    (decode m x).val = y ∧ (decode m x).work ≤ 2*(m+1)*rate N ∧ (decode m x).peak = 0 := by
  have h : ∀ i : Fin m, Post (x.2.read i) (rate N) 0 (fun u => u = y.2 i) :=
    fun i => ⟨hx.2.2 i,rate_read _ i hx.2.1,(x.2.read_cost i).2.le⟩
  have r := fill_ok h
  refine ⟨Prod.ext hx.1 (funext r.val),?_,Nat.eq_zero_of_le_zero r.peak⟩
  apply (Nat.add_le_add_right r.work 16).trans
  have hn := rate_large N
  have hm := Nat.mul_le_mul_left m hn
  unfold fillW
  ring_nf
  omega

def payment (d m c a w : ℕ) :=
  (space d m + (c*w+a) + 2*(m+1) + 2)*rate (volume d m+w)

variable [Field K] [DecidableEq K] {p₀ : Procedure d m}
    {B : Basic m K} {z : Vector K d} {g : Gauge K}

@[macro_inline] def supply (e : EC p₀ c a) (h : K → ℕ) (z : Vector K d) (B : Buf m K) :
    Run (ℕ × Support m) :=
  chain (encode z B) fun x => chain (e.run h x) (decode m)

theorem supply_same (e : EC p₀ c a) (u v : K → ℕ) (z : Vector K d) (B : Buf m K) :
    Same (supply e u z B) (supply e v z B) :=
  Same.chain ⟨rfl,rfl⟩ fun x => (e.same u v x).chain (fun _ => ⟨rfl,rfl⟩)

theorem supply_ok (e : EC p₀ c a) {y : Reply m K}
    (h : ((p₀.run (height g) (z.get,B.buf))).Meets y w b) :
    (supply e (height g) z B.buf).Meets y (payment d m c a w) b := by
  have hx := encode_ok z B.buf
  have hs := e.ok (height g) hx.rep
  have hr := hs.rep
  rw [h.1] at hr
  obtain ⟨hv,ht,hp⟩ := decode_ok hr
  have hw := h.2.1
  have hm := rate_mono (Nat.add_le_add_left hw (volume d m))
  have hc := hs.paid.trans (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left c hw) _) hm)
  have hd := ht.trans (Nat.mul_le_mul_left _ hm)
  have hi := hx.spent.trans (Nat.mul_le_mul_left _ (rate_mono (Nat.le_add_right _ w)))
  have hh := rate_large (volume d m+w)
  dsimp only [Run.Meets,supply,chain,payment]
  refine ⟨hv,?_,?_⟩
  · rw [Nat.add_mul _ 2,Nat.add_mul _ (2*(m+1)),Nat.add_mul (space d m)]
    omega
  rw [hx.peak,hp,hs.peak,Nat.max_zero,Nat.zero_max]
  exact h.2.2

theorem supplied (e : EC (answer full q s f) c a)
    (hq : Stage.Achieves q (2*m) 0 w P) (hs : Stage.Achieves s 2 0 t Q)
    (hh : Envelopes Q H) (hf : Inspects f v G) (hb : B.Small g b)
    (hz : Stage.Alphabet g (b+5) z.get) :
    Post (supply e (height g) z B.buf)
      (payment d m c a (answerW full m w t v)) (answerH P Q H m d G b) (Keeps full B) := by
  obtain ⟨y,hy,hk⟩ := answer_ok hq hs hh hf hb hz full
  have h := supply_ok e (B:=B) (z:=z) hy
  exact ⟨h.1.symm ▸ hk,h.2.1,h.2.2⟩

end Rank2.OnlineExtension
