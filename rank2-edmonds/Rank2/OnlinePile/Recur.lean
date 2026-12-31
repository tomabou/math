import Rank2.OnlinePile.Propose
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open Circuit.Job

@[macro_inline] def start (E : Engine d m (Channel p)) (Z : Code A (Point d)) (c t : ℕ) :
    Propose E Z c t 0 := by
  intro l x hx q e
  cases l with
  | nil =>
    change EC (pile E Z 0 [] q.spec) _ _
    erw [pile]
    exact e.center.control.mono (by unfold charge;omega) le_rfl
  | cons j l =>
    change EC (pile E Z 0 (j.source.spec::Jobs.view l) q.spec) _ _
    erw [pile]
    exact j.payload.point.control.mono (by unfold charge;omega) le_rfl

@[macro_inline] def next (f : Runner E c) (z : EC Z c t) (r : Propose E Z c t n)
    (hc : 5000+2*t ≤ c) : Propose E Z c t (n+1) := by
  intro l x hx q e
  cases l with
  | nil =>
    change EC (pile E Z (n+1) [] q.spec) _ _
    erw [pile]
    exact e.center.control.mono (by unfold charge;omega) le_rfl
  | cons j l =>
    let l' := j::l
    have hm : 1 ≤ volume (Jobs.view l') := by rw [show l'=j::l from rfl,view_cons,volume_cons];omega
    change EC (pile E Z (n+1) (j.source.spec::Jobs.view l) q.spec) _ _
    erw [pile]
    apply EC.up (a:=1)
    · refine preload (c:=charge c t n) (a:=0) (fun _ => divide l') rfl
        (divided l').2.2 ?_ Station.fold_cost
      intro v hv
      have h₁ : Group.Ok (first (Jobs.view l')) v.1 := by rw [hv];exact (divided l').1
      have h₂ : Group.Ok (last (Jobs.view l')) v.2 := by rw [hv];exact (divided l').2.1
      exact gather r e hx z f v.1 v.2 h₁ h₂ hm hc
    · omega

@[macro_inline] def propose (f : Runner E c) (z : EC Z c t) (hc : 5000+2*t ≤ c) :
    ∀ n, Propose E Z c t n :=
  Online.descend (P:=fun n => Propose E Z c t n)
    (fun _ => start E Z c t) (fun _ r => next f z (fun l x hx q e => r () l x hx q e) hc)

end Rank2.OnlinePile

