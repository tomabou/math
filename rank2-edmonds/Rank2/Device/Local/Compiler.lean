import Rank2.Device.Local.Quick
import Rank2.OnlinePivot.Speed

/-! Link the two variable-scale readers to the pivot schedule. Proof
objects describing all the successful perturbations are erased. The
matrix table and two integer bounds remain fixed throughout the run. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Device.Pivot
open Online OnlinePivot
variable {X Y : Type} {Q l : ℕ} {R : UniformMM.Config}

structure Recipe (u : X → Station) (v : Y → Boundary) where
  panel : Panel X Y
  B : ℕ
  Q : ℕ
  l : ℕ
  R : UniformMM.Config
  η : Guard ℝ
  proof : ∃ g : Given Q l R, g.δ = η.spec ∧ g.plan = (localStep u v panel).f.spec

def Recipe.spec {u : X → Station} {v : Y → Boundary} (p : Recipe u v) :
    Guard (Given p.Q p.l p.R) := Guard.wrap p.proof.choose

theorem Recipe.valid {u : X → Station} {v : Y → Boundary} (p : Recipe u v) :
    p.spec.spec.δ = p.η.spec ∧ p.spec.spec.plan = (localStep u v p.panel).f.spec := by
  rw [spec,Guard.spec_wrap]
  exact p.proof.choose_spec

@[noinline,nospecialize] def execute (s : LocalStep) (B : ℕ) (g : Guard (Given Q l R))
    (h : g.spec.plan = s.f.spec) : Routine where
  f := Guard.wrap (g.spec.program B)
  c := Given.coefficient Q s.c
  a := 676
  run := by
    rw [Guard.spec_wrap]
    exact Given.online g (z:=s.c) (by rw [h]; exact s.run) B

@[noinline,nospecialize] def compile (u : X → Station) (v : Y → Boundary) (p : Recipe u v) :
    Routine :=
  execute (localStep u v p.panel) p.B p.spec p.valid.2

theorem advances {u : X → Station} {v : Y → Boundary} (hu : Serves u) (hv : Borders v) :
    Advances (compile u v) := by
  intro ε hε B
  have hδ := half_pos hε
  obtain ⟨Q,C,G,R,hb⟩ := bank hδ
  obtain ⟨x,l,D,P,hD,hp⟩ := quick hu hv hδ ((Q+4)^400)
  let g : Given Q l R := ⟨C,G,ε/2,D,P,hδ,hD,hb,(localStep u v x).f.spec,hp⟩
  let p : Recipe u v := ⟨x,B,Q,l,R,Guard.wrap (ε/2),g,
    (Guard.spec_wrap _).symm,rfl⟩
  refine ⟨p,100*(Q+4)^288,?_⟩
  change Rated (Guard.wrap (p.spec.spec.program B)).spec _ _ _
  rw [Guard.spec_wrap]
  exact p.spec.spec.rated hε (p.valid.1.trans (Guard.spec_wrap _)) B

end Rank2.Device.Pivot
