import Rank2.OnlineExposure.Strategy
import Rank2.OnlineExposure.Batch
import Rank2.Forest.ExposureSpeed
import Rank2.OnlineInner.Root

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program
variable [Field K] {g : Gauge K} {z : Fin d → K} {u₀ : Fin m → K} {D₀ : Book m k K}
  {G : Roads m} {S : Schedule m} {a₀ : Lanes.Data m} {M : Surface m K}
  {σ : Fin 6 → Fin m} {T : Finset (Fin 6)} {l₀ : Fin 6} {t : K}
  {E : Engine} {f : Gear d m k}
open Internal.Bridge (frames)
open Polynomial

noncomputable def startCode (k : ℕ) (q : Script d m k) : Exposer d m :=
  (Device.prepare d m k).seq q.code

def startEC (k : ℕ) (q : Script d m k) : EC (startCode k q) speed (512+65536+1) :=
  ((prepareEC d m k).mono (by decide) le_rfl).seq q.run

theorem start_lower (k : ℕ) (q : Script d m k) : AtLeast (startCode k q) m := by
  have ho : AtLeast (Device.origin d m) m := by
    exact AtLeast.weaken (AtLeast.tab _) (by simp)
  intro K _ _ h x
  have hh := ho h x
  unfold startCode Device.prepare
  rw [Code.run,Run.bind_work,Code.run,Run.bind_work]
  apply Nat.le_add_right_of_le
  apply Nat.le_add_left_of_le
  rw [Code.run,Run.bind_work]
  apply Nat.le_add_right_of_le
  rw [Code.run,Run.bind_work]
  exact Nat.le_add_right_of_le hh

theorem budget (m : ℕ) : m*m + (m*m + Audit.Play.rounds m) ≤ 4*capacity m := by
  unfold Audit.Play.rounds Audit.Play.phaseOne Audit.Play.phaseTwo capacity second
  nlinarith

theorem compiled {f : Gear d m (frames m)} {tr : Travel d m (frames m)}
    {P : ℕ[X]} (htr : Travels f tr) (o : Fin m) (j : ℕ → ℕ)
    (hl : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h : ℕ} {z : Fin d → K}
      {a : Left m K} {C : Mid m K} {b : Right m K}, Admissible g h z a C b →
      Bridge.Limit g h (absoluteH m h) (j h) a C b)
    (hp : ∀ h, max h (capH f (j h)) ≤ P.eval (h+d+m)) :
    ExposeCorrect (startCode _ (startup tr f.reserve o)) (4*totalW f) P := by
  intro K _ _ g h z a C b e _ hm _
  have ht := (Cert.startup (hd:=f.reserve) htr o).run (firstState e (hl e) _) (begins e hm _)
  refine (Yields.seq (prepare_ok e _) ht).weaken ?_ (hp h)
  have hh := Nat.mul_le_mul_right (unitFee (frames m)) (budget m)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4] at hh
  unfold totalW startW Device.bill
  omega


end Program

end Rank2.OnlineExposure
