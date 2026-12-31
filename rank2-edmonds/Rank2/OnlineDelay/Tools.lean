import Rank2.OnlineRect.Skinny
import Rank2.OnlineThin.Speed
import Rank2.Meso.Tools

/-! Matrix operations for a short simultaneous displacement. The
four products share one square scheme. The two rank computations
share one elimination scheme. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect UniformMM Forest Forest.Stripe Meso Meso.Strip
variable {m n p s M N B G w : ℕ} {ε : ℝ}

structure Schemes where
  mul : Config
  solve : Config

noncomputable def tools (a : Schemes) (m n p s M N : ℕ) : Tools m n p s where
  square := (small a.mul N).rows (fun _ => steps N M) _ _ _
  left := (small a.mul N).rows (fun _ => steps N M) _ _ _
  core := (small a.mul N).rows (fun _ => steps N M) _ _ _
  right := (small a.mul N).sum _ _ _ (steps N M)
  den := OnlineThin.solver a.solve N _ _
  row := OnlineThin.solver a.solve N _ _

def Equipped (a : Schemes) (ε : ℝ) (c f : ℕ) (D : ℝ) :=
  ∀ m n p s M N : ℕ, 0 < N → N ≤ M → Fintype.card (Line s) ≤ N →
    Fintype.card (Line m) ≤ M → Fintype.card (Fin n) ≤ M → Fintype.card (Fin p) ≤ M →
    ∃ w, Strip.Ready (tools a m n p s M N) M N w (c*N+M+1) (f*(8*N)) ∧
      (w:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε)

theorem equipped (hε : 0 < ε) :
    ∃ a c f D, 0 < D ∧ Equipped a ε c f D := by
  obtain ⟨R,C,A,hA,hp⟩ := OnlineRect.products hε
  obtain ⟨S,F,D,hD,hg⟩ := OnlineThin.speed hε
  refine ⟨⟨R,S⟩,C,F,A+4*D,by positivity,?_⟩
  intro m n p s M N hn hl hs hm hi hj
  have hw := hs.trans hl
  obtain ⟨t,hf,ht⟩ := hp N M hn hl
  obtain ⟨r,ha,hr⟩ := hg N hn (Line s) (Line s) hs
  obtain ⟨k,hb,hk⟩ := hg N hn (Line s) (Fin p) hs
  refine ⟨t+r+k,⟨hn,hl,hs,hm,hi,hj,
    (hf.dmb _ _ _ hw hs hs).weaken (by omega) le_rfl,
    (hf.dmb _ _ _ hi hs hs).weaken (by omega) le_rfl,
    (hf.dmb _ _ _ hm hs hs).weaken (by omega) le_rfl,
    (hf.mbd _ _ _ hs hs hj).weaken (by omega) le_rfl,
    Strip.gauss ha (by omega),Strip.gauss hb (by omega)⟩,?_⟩
  have hu : (r:ℝ) ≤ D*(M+M:ℝ)*(N:ℝ)^(5/4+ε) := hr.trans (by gcongr)
  have hv : (k:ℝ) ≤ D*(M+M:ℝ)*(N:ℝ)^(5/4+ε) := hk.trans (by gcongr)
  push_cast
  linarith only [ht,hu,hv]

end Rank2.OnlineDelay
