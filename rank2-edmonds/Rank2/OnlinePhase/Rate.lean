import Rank2.OnlinePhase.Pricing

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}



open Forest.Secant (allocate allocated)
open Polynomial Finance
open OnlineLocal.StationRun (Rated)

theorem earmark (h : K → ℕ) (x : A K) (m : ℕ) [Field K] [DecidableEq K] :
    Run.Meets ((allocate (reserve m)).run h x) x (fee m) 0 := by
  rw [allocated]
  exact ⟨rfl,le_rfl,le_rfl⟩

theorem rated (U : Assets f d m p) (j : Design m n p)
    {Q : ℕ[X]} (he : f.η ≤ 1)
    (hQ : ∀ c h, Numerical.phaseH f j c d h ≤ Q.eval (c+d+m+h)) :
    Meso.PhaseOK (phase U j) (j.gap-1)
      (Tariffs.phase (coefficient f+6) f.η m j.rate) Q := by
  intro K _ _ g c h z a s x r L C R hz ha hx hs
  obtain ⟨y,hy,hb,hk⟩ := Numerical.phase_ok (costs he U j) hQ K g c h z a s x r L C R hz ha hx hs
  exact ⟨y,(Code.seq_meets (earmark _ _ _) hy).weaken (duration U j)
    (Nat.zero_max _).le,hb,hk⟩

theorem serve (U : Assets f d m p) (j : Design m 0 p)
    {D ε : ℝ} {Q : ℕ[X]} (he : f.η ≤ 1) (hs : j.single = true)
    (hQ : ∀ c h, Still.peakBound f j d c h ≤ Q.eval (c+h+m+d))
    (hd : ∀ Y Z : Memory m p,
      (Tariffs.still (coefficient f+6) f.η m j.block j.rate (drop Y Z) : ℝ) ≤
        Station.charge D ε Y Z) : Rated (step U j) D ε Q := by
  intro A B Y k K _ _ g c h z C R x v a P w b hr hk
  have ht : Runs g (Still.call Y U j k) (a,z,C,R,x,v)
      (fun y => P y ∧ fee m ≤ w) (w-fee m) (max (Still.peakBound f j d c h) b) := by
    refine Still.called (costs he U j) hs hr ?_
    intro Z C' R' y v' hz
    obtain ⟨r,hw,hk⟩ := hk Z C' R' y v' hz
    have ht := (Nat.cast_le.mpr (localDuration U j Y Z)).trans (hd Y Z)
    have ha : r + (fee m + Loop.fee (multiplier f m) j U Y (some Z)) ≤ w := by
      exact_mod_cast (add_le_add_right ht (r:ℝ)).trans hw
    exact ⟨r,by omega,hk.change (fun _ hy => ⟨hy,by omega⟩)⟩
  obtain ⟨y,hy,hp,hw⟩ := ht
  have hv := earmark (A:=Station.Input d m p) (height g) (z,C,R,x,v) m
  have hz := Code.pair_meets (Ref.fst g a (B:=Station.Input d m p) (z,C,R,x,v)).meets
    (Code.seq_meets (Ref.snd g a (B:=Station.Input d m p) (z,C,R,x,v)).meets hv)
  exact ⟨y,(Code.seq_meets hz hy).weaken (by omega)
    (by simp only [Nat.zero_max]; exact max_le_max (hQ c h) le_rfl),hp⟩

end Rank2.OnlinePhase

