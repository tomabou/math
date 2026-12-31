import Rank2.OnlineInner.Contract
import Rank2.OnlineInner.Bridge
import Rank2.OnlineInner.Visit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal 
variable {m d k L c a b : ℕ} {A B : Wire}


/-! One executable plan for both requests. The two atom providers
may use independent constants, while the grid bounds remain uniform. -/

def Supported (need : Bool) (ε : ℝ) :=
  ∃ (f : Family) (c a : ℕ), Rates f need (Star.exponent need ε) ∧ Nonempty (Runs f c a)

noncomputable def pair (S : Align) (f g : Family) : Plan :=
  ⟨fun d m => .seq (join f d m) .fst, S.apply (join g)⟩

def programs (S : Align) (f g : Guard Family) {u v : ℕ}
    (e : Runs f.spec c a) (t : Runs g.spec u v) :
    Executes (pair S f.spec g.spec) (permit+1+(c+a+u+v+2097152)) 352 where
  tell d m := (((play e d m).seq EC.fst).mono (by omega) (by decide))
  showAt d m := (alignPlay S (play t) d m).mono (by omega) le_rfl

theorem from_atoms {ε : ℝ} (he : 0 < ε)
    (h₀ : Supported false ε) (h₁ : Supported true ε) : Ready ε := by
  obtain ⟨f,c,a,hf,⟨e⟩⟩ := h₀
  obtain ⟨g,u,v,hg,⟨t⟩⟩ := h₁
  have hj := joined (need:=false) (s:=9/4+ε) hf (by linarith)
  obtain ⟨S,hs⟩ := final_rate he (gives he hg)
  refine ⟨pair S f g,permit+1+(c+a+u+v+2097152),352,?_,hs,?_⟩
  · obtain ⟨l,D,P,hD,h⟩ := hj
    refine ⟨l,D,P,hD,?_⟩
    intro d m hd
    obtain ⟨w,hw,hb⟩ := h d m hd
    exact ⟨w,hw.decision,hb⟩
  · have p := programs (c:=c) (a:=a) (u:=u) (v:=v) S (Guard.wrap f) (Guard.wrap g)
    rw [Guard.spec_wrap,Guard.spec_wrap] at p
    exact ⟨p e t⟩

end Rank2.OnlineInner
