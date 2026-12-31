import Rank2.Device.Main.Search
import Rank2.OnlineExtension.Ready

/-! Shared alphabet and independent rank verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Rank2.Device
open OnlineExtension
variable {X : Type} {δ : ℝ}

structure Pair (mk : X → Resources) where
  search : Search mk
  restart : Phase.Start X
  grid : ℕ
  rank : UniformMM.Config

@[noinline,nospecialize] def together (a : Routine) (b : Trial) (N : ℕ) (B : UniformMM.Config) :
    Kernel := ⟨N,a.c,b.c,b.a,a.a,a.f,b.f,a.run,b.run,B⟩

@[noinline,nospecialize] def kernel (mk : X → Resources) (s : Pair mk) : Kernel :=
  together (search mk s.search) (Phase.start mk s.restart) s.grid s.rank

theorem pair {mk : X → Resources} (h : Supplies mk) (hδ : 0 < δ) :
    ∃ p : Pair mk, 0 < (kernel mk p).l ∧ (kernel mk p).Checks δ := by
  obtain ⟨q,l,A,P,hA,hq⟩ := searches h hδ
  obtain ⟨s,r,T,Q,hT,hs⟩ := Phase.restarts h δ hδ
  obtain ⟨B,G,V,hV,hv⟩ := inspection hδ
  let N := 1+l+r
  let p : Pair mk := ⟨q,s,N,B⟩
  refine ⟨p,by change 0 < N;unfold N;omega,A,T,V,P,Q,G,hA,hT,hV,?_⟩
  intro m
  obtain ⟨w,h₁,hw⟩ := hq _ _ _ _ (Assembly.size (show l ≤ N by unfold N;omega) m)
  obtain ⟨t,h₂,ht⟩ := hs _ _ _ _ (Assembly.size (show r ≤ N by unfold N;omega) m)
  obtain ⟨v,h₃,hu⟩ := hv m
  exact ⟨w,t,v,h₁,hw,h₂,ht,h₃,hu⟩

end Rank2.Device
