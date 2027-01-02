import NR15.Root.HiSlowPay
import NR15.Root.HiCapsule
import NR15.Root.HiRate
import NR15.Root.HiSignalCost
import NR53.UncutIssued
import NR53.SanderlingBuilt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}

variable (U : I → Signal F c)
local notation "X" => (fun i => Body.code (Signal.v (U i)))
local notation "T" => (fun i => Signal.t (U i))
local notation "M" => (fun i => Signal.x (U i))
local notation "V" => (fun i => Signal.pair (U i))
local notation "P" => (fun i => scale (T i) (M i) (Body.j (Signal.v (U i))))
local notation "B" => (fun i => Epoch.rate δ l (size (T i)))
local notation "Q" => (fun i => Epoch.factor l (total (size (T i))))
variable (d : 0 < δ) (a : 4194304 ≤ c) (z : 5000 ≤ l)


theorem waiting_light {d : 0 < δ} (q : Station.Waiting d t x (Study.span t))
    (s : Search.Labels) (p : Mouth.Scale) :
    Renew.Small (result t (Station.freshen t x) s p) (200*Study.span t) := by
  obtain ⟨_,_,z⟩ := q.prepared.sites
  exact Renew.Fresh.moved (q.current.stay.fresh (Study.radius_bound t).1 (Study.radius_bound t).2.2)
    (by have := (Study.sup t).2.2.1;omega) (fits (s:=s) (p:=p) z) q.prepared.sums

include a z d
set_option maxHeartbeats 350000 in
theorem extend (e : ∀ i, quick (T i) (M i) ≠ true) :
    ∃ w : I → Body F, (∀ i, Advances (U i) (w i)) ∧
      Paced F X (fun i => (w i).code) (fun i => Epoch.reserve δ l (size (T i))) Q := by
  let D := fun i => Epoch.reserve δ l (size (T i))
  have b : Budget D := fun i => ((sized _).ample d.le l).trans ((sized _).budget d.le l)
  have q := fun i => waiting (U i).march.active (U i).fresh d
  obtain ⟨j⟩ := issuer F
  obtain ⟨engine⟩ := Timeline.Track.Wide.numerical j d
  obtain ⟨S,W,f,p⟩ := full T M P q engine (fun i => e i)
  let Y i := result (T i) (Station.freshen (T i) (M i)) (S i) (P i)
  have r : ∀ i, Resting (T i) (Y i) (U i).v.j := fun i => (follows (U i) (f i)).2.1
  refine ⟨fun i => (r i).body (Station.gridAt (T i) (Y i)).1,fun i => generous (U i) a (f i),?_⟩
  have w : ∀ i, rate δ (T i) (h₀ (T i)) ≤ D i := fun i =>
    (action_cost (T i) d.le (by omega : 6 ≤ l) _).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (small_h _)) (zero_le_one.trans ((sized _).ample d.le _)))
  have h := ((pay_setup (l:=l) U d.le).mono (U:=D) (fun _ => (sized _).budget d.le l)).paced Q
  have y := (h.fst.fst.pair h.snd).seq ((p.mono w).cap (fun _ => span_bound _ (by omega : 5 ≤ l)))
  exact slow_pay (fun i => (U i).v) Y r d z (fun i => waiting_light (q i) (S i) (P i)) y.fst

end Glide
end NR15.Root.High
