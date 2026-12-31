import Rank2.OnlineRetry.Trial

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


open Travel (Rules Result)
variable {hd : 15 ≤ d}

@[macro_inline] def receipt (s : ℕ) (z : History Y k) (f : Log m) : Result Y :=
  ⟨Guard.wrap (⟨s,z.view,(record Y f).2⟩ : Retry.Receipt m Y.nodes),
    by rw [Guard.spec_wrap];exact ⟨s,rfl,z.data,⟨fun i => (f.get i).2,fun i => by simp [record]⟩⟩⟩

theorem receipt_eq (s : ℕ) (z : History Y k) (f : Log m) :
    (receipt s z f).view = ⟨s,z.view,(record Y f).2⟩ := Guard.spec_wrap _

abbrev charge (m n t u : ℕ) := turning m (n+2) (t+2) u + 64

abbrev grant (m n t u r : ℕ) := r*charge m n t u + 4

abbrev Steps (hd : 15 ≤ d) (Y : Memory m p) (E : Engine d m (Channel p))
    (Z : Code A (Point d)) (D : Depot A m (Channel p) Unit) (n u N t : ℕ)
    (l : Rules m p) (r : ℕ) :=
  ∀ (k : ℕ), k+r ≤ n+2 → ∀ s (z : History Y k),
    FF' (Retry.loop hd Y.forest Board.live E n u Z D l r s z.view)
      (Result.view (Y:=Y)) N (grant m n t u r)

@[macro_inline] def advance (hd : 15 ≤ d)
    (F : Runner E c) (g : EC Z c t) (e : OnlinePile.Accessor D c t) (v : Layout Y)
    (l : Rules m p) (n u : ℕ) (hl : l.length ≤ 2*u)
    (hb : Budget c (t+2+2+4) n n N)
    (ih : Steps hd Y E Z D n u N t l r) : Steps hd Y E Z D n u N t l (r+1) := by
  intro k hk s z
  have hc := hb.base
  have ht := hb.low
  have hw : k*m ≤ (n+2)*m := Nat.mul_le_mul_right _ (by omega)
  rw [Retry.loop,Retry.next]
  let a := trial hd F ((EC.fst.seq g).up (show 1+t+1 ≤ t+2 by omega))
    (EC.snd.up (by omega)) z (e.before (Point m) (by omega)) v l n u s hl (by omega) hb
  refine ((a.save EC.fst).bind (b':=grant m n t u r) ?_).pad ?_
  · intro w
    cases w with
    | done f =>
      have hu := FF'.send (view:=Result.view (Y:=Y))
        (V:=fun _ => Point m) (receipt s z f) (EC.snd (A:=A) (c:=N))
      exact (hu.relabel (by rw [receipt_eq];rfl)).pad (by unfold grant;omega)
    | more w => exact ih (k+1) (by omega) (4*s) w
  unfold grant
  rw [Nat.succ_mul]
  unfold charge turning
  omega

end Rank2.OnlineRetry

