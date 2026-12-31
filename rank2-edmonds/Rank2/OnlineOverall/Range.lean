import Rank2.OnlineOverall.Band

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

theorem relax {F : Meso.Phase d n p m} {P : ℕ[X]}
    (h : Meso.PhaseOK F (k-1) a P) : Meso.PhaseOK F k a P := by
  intro K _ _ g b t z x s y r W C R hz hx hy hs
  obtain ⟨u,hu,hb,hd⟩ := h K g b t z x s y r W C R hz hx hy hs
  refine ⟨u,hu,hb,hd.imp_right fun h => ?_⟩
  exact h.trans (Nat.add_le_add_left (Nat.sub_le ..) _)

theorem mid_guard (τ : Guard ℝ) (ξ : Guard (ℝ × ℝ))
    (v : Pair ξ.spec.1 ξ.spec.2) (hc : OnlinePhase.Certified) (r : Equipment l c t a b q)
    (hf : r.rates.spec.η ≤ 1)
    (hs : OnlineSchedule.Range τ.spec ξ.spec.1 ξ.spec.2 ε r.rates.spec.η) :
    OnlineMeso.Mid τ.spec ξ.spec.1 ξ.spec.2 ε := by
  obtain ⟨h,L,D,hD,hs⟩ := hs (Finance.coefficient r.rates.spec+6)
  choose j hv using hs
  have vp : BandPlaced j h ξ.spec.1 L := fun m n p k hn hp hk hu => (hv m n p k hn hp hk hu).1
  have e : Nonempty (OnlineMeso.BandEC (r.band j) l (q+1) τ.spec ξ.spec.2) := by
    rw [← Guard.spec_wrap j] at vp ⊢
    exact ⟨r.bandRun τ ξ v h (Guard.wrap j) vp⟩
  obtain ⟨P,hP⟩ := Upper.phase r.rates.spec L
  refine ⟨r.band j,l,q+1,⟨D,P,hD,?_⟩,e⟩
  intro d n p m k hr hk hu
  rw [r.band_eq j hr hk hu]
  have v := vp m n p k hr.1 hr.2.1 hk hu
  have hh := hc.rated (r.plans d m p hr.2.1 hr.2.2) _ (Q:=P) hf
    (fun c u => hP _ v.height c d u)
  rw [← v.gap] at hh
  exact ⟨_,relax hh,(hv _ _ _ _ _ _ _ _).2⟩

theorem mid (v : Pair β γ) (hc : OnlinePhase.Certified) (r : Equipment l c t a b q)
    (hf : r.rates.spec.η ≤ 1) (hs : OnlineSchedule.Range α β γ ε r.rates.spec.η) :
    OnlineMeso.Mid α β γ ε := by
  have e := mid_guard (l:=l) (c:=c) (t:=t) (a:=a) (b:=b) (q:=q) (ε:=ε)
      (Guard.wrap α) (Guard.wrap (β,γ))
  rw [Guard.spec_wrap,Guard.spec_wrap] at e
  exact e v hc r hf hs

end Rank2.OnlineOverall
