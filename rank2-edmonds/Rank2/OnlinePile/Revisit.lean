import Rank2.OnlinePile.Limit
import Rank2.OnlinePile.Carry
import Rank2.OnlinePile.Execute

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
variable {D : Depot A m (Channel p) Unit} {x : UniformForest.Road m} {V : Support m}

open Circuit.Job

theorem carry_in (B : Wire) (l : List (Work A m p)) :
    Inside (footprint (copy (Code.fst (B:=B)) l)) (footprint l) := by
  rw [footprint_copy];exact Inside.refl _

@[macro_inline] def passed (f : Runner E c) (y : EC Z c t) (hc : 5000+2*t ≤ c) (n : ℕ) :
    Propose E Z c t n :=
  fun l x h q e => pileRun f y hc n l x h q e

@[macro_inline] def revisit (f : Runner E c) (z : EC Z c t) (l : Jobs A m p c t)
    {q : Desk (Both A B) m (Channel p) Unit (count (footprint (Jobs.view l)))}
    (hx : x.Fits (footprint (Jobs.view l))) (e : Station q c (t+2)) (hn : 0 < n)
    (hc : 5100+2*t ≤ c) :
    EC (pile E (.seq .fst Z) n (copy (Code.fst (B:=B)) (Jobs.view l))
        (q.narrow (carry_in B _))) (charge c (t+2) n+1) (t+2+1+1) := by
  have hs : AtLeast (pile E (.seq .fst Z) n (copy (Code.fst (B:=B)) (Jobs.view l))
        (q.narrow (carry_in B _))) (volume (Jobs.view l)) :=
    AtLeast.weaken (pile_volume hn _ _) (by rw [volume_copy])
  refine preload (fun _ => carry B l) rfl
    (by have := (carry_ok B l).2;omega) ?_ hs
  intro v hv
  let g := Code.fst (A:=A) (B:=B)
  have ho : x.Fits (footprint (copy g (Jobs.view l))) := by rw [footprint_copy];exact hx
  have hh : Jobs.view v = copy g (Jobs.view l) := by rw [hv]; exact (carry_ok B l).1
  have hu : x.Fits (footprint (Jobs.view v)) := by rw [hh];exact ho
  have h := passed (E:=E) (Z:=g.seq Z) f ((EC.fst.seq z).up (show 1+t+1 ≤ t+2 by omega))
    (by omega) n
  exact Guard.call (P:=fun q => Station q c (t+2) →
      EC (pile E (.seq .fst Z) n (copy g (Jobs.view l)) q) (charge c (t+2) n) (t+2+1))
    (Eq.mp (congrArg (fun k => ∀ q : Guard (DeskAt k), Station q.spec c (t+2) →
      EC (pile E (g.seq Z) n k q.spec) (charge c (t+2) n) (t+2+1)) hh) (h v x hu))
    _ (e.narrow ho hx (carry_in B _))

end Rank2.OnlinePile

