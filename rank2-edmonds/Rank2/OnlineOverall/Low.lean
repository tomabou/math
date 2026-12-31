import Rank2.OnlineOverall.Startup

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

theorem low (hc : OnlinePhase.Certified) (r : Equipment l c t a b q)
    (hf : r.rates.spec.η ≤ 1)
    (hs : OnlineSchedule.Short ε r.rates.spec.η) :
    OnlineMeso.Small ε ∧ OnlineLocal.StationRun.Fast ε := by
  obtain ⟨h,L,D,hD,hs⟩ := hs (Finance.coefficient r.rates.spec+6)
  choose j hv using hs
  have vp : ShortPlaced j h L := fun m n p hn hp => (hv m n p hn hp).1
  have e₁ : Nonempty (OnlineMeso.ShortEC (r.short j) l (q+1)) := by
    rw [← Guard.spec_wrap j] at vp ⊢
    exact ⟨r.shortRun h (Guard.wrap j) vp⟩
  have e₂ : Nonempty (OnlineLocal.StationRun.Equipped (r.serve j) l (q+1)) := by
    rw [← Guard.spec_wrap j] at vp ⊢
    exact ⟨r.serveRun h (Guard.wrap j) vp⟩
  constructor
  · obtain ⟨P,hP⟩ := Upper.phase r.rates.spec L
    refine ⟨r.short j,l,q+1,⟨D,P,hD,?_⟩,e₁⟩
    intro d n p m hr
    rw [r.short_eq j hr]
    have v := vp m n p hr.1 hr.2.1
    have hh := hc.rated (r.plans d m p hr.2.1 hr.2.2) _ (Q:=P) hf
      (fun c u => hP _ v.height c d u)
    rw [← v.gap] at hh
    exact ⟨_,hh,(hv _ _ _ _ _).2.1⟩
  obtain ⟨P,hP⟩ := Upper.still r.rates.spec L
  refine ⟨r.serve j,l,D,P,q+1,hD,?_,e₂⟩
  intro d m p hd _ hp
  rw [r.serve_eq j hd hp]
  have v := vp m 0 p (Nat.zero_le _) (Equipment.small_columns hp)
  exact hc.serves _ _ hf v.single.symm
    (fun c u => hP _ v.height c u d) (fun Y Z => (hv _ _ _ _ _).2.2 (drop Y Z))

end Rank2.OnlineOverall
