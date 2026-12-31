import Rank2.OnlineExposure.Travel
import Rank2.OnlineExposure.Start
import Rank2.OnlineExposure.Contract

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
open Internal.Bridge (frames frames_pos)
open Polynomial

namespace Engine
variable (E : Engine)

def work (d k : ℕ) (hk : 0 < k) (o : Fin m) : Script d m k :=
  if h : 6 ≤ d ∧ E.table.D+1 ≤ d then
    startup (E.move k hk h.1 (by unfold Enough;rw [←E.table.hD];exact h.2)) h.1 o
  else Cmd.attach (replyEC d k o o o)

noncomputable def plan : Plan :=
  fun d m hm => startCode _ (E.work d (frames m) (frames_pos m) (⟨0,by omega⟩ : Fin m))

def execute : Executes E.plan (speed+1) (512+65536+1+1+1) := by
  intro d m hm
  refine openFrame (m:=m) ?_ (start_lower _ _)
  intro k hk
  exact (startEC k (E.work d k (by rw [hk]; exact frames_pos m)
    (⟨0,by omega⟩ : Fin m))).adjust (by subst k;rfl)

end Engine

theorem Matches.compiled {f : Gear d m (frames m)} (hE : Matches E f)
    {P : ℕ[X]} (hm : 5 ≤ m) (j : ℕ → ℕ)
    (hl : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h : ℕ} {z : Fin d → K}
      {a : Left m K} {C : Mid m K} {b : Right m K}, Admissible g h z a C b →
      Bridge.Limit g h (absoluteH m h) (j h) a C b)
    (hp : ∀ h, max h (capH f (j h)) ≤ P.eval (h+d+m)) :
    ExposeCorrect (E.plan d m hm) (4*totalW f) P := by
  have hy : 6 ≤ d ∧ E.table.D+1 ≤ d := ⟨f.reserve,by rw [E.table.hD];exact f.wide⟩
  rw [Engine.plan,Engine.work,dite_eq_left hy]
  exact Program.compiled hE.move ⟨0,by omega⟩ j hl hp


end Program

end Rank2.OnlineExposure
