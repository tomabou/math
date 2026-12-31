import Rank2.Device.Local.Runner
import Rank2.OnlineLocal.Speed

/-! Wiring two readers to a common bounded test. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rank2.Device.Pivot
open Online OnlineLocal Local Local.Improve
variable {X Y : Type}

structure Panel (X Y : Type) where
  first : Reader X
  second : Reader X
  test : Y
  T : ℕ
  i : ℕ
  hi : 2 ≤ i

structure Assembly where
  f : Guard Profile
  l : ℕ
  c : ℕ
  run : Profile.Parts f.spec l c

@[noinline,nospecialize] def connect (r u : Readout) (b : Boundary) (i T : ℕ) :
    Assembly := by
  let l := 2*i+r.l+u.l+T
  let c := r.c+u.c+b.c+b.a
  refine ⟨Guard.wrap ⟨r.f.spec,u.f.spec,b.f.spec⟩,l,c,?_⟩
  rw [Guard.spec_wrap]
  refine ⟨RunnerPlan.Works.mono r.run (by unfold l;omega) (by unfold c;omega),
    RunnerPlan.Works.mono u.run (by unfold l;omega) (by unfold c;omega),?_⟩
  intro d m
  exact (b.run.resolve d m).mono (by unfold c;omega) (by unfold c;omega)

def assemble (u : X → Station) (v : Y → Boundary) (x : Panel X Y) : Assembly :=
  connect (read u x.first) (read u x.second) (v x.test) x.i x.T

variable {u : X → Station} {v : Y → Boundary}

theorem mounted (hu : Serves u) (hv : Borders v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : Panel X Y) (a : Pack), Profile.Valid (assemble u v x).f.spec
      a δ x.i (assemble u v x).l := by
  obtain ⟨i,hi⟩ := OnlineFast.radix_for hδ
  obtain ⟨A,P,hA,ha⟩ := OnlineFast.labels hi
  obtain ⟨r,D,Q,hD,hd⟩ := reading hu (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨s,H,R,hH,hh⟩ := reading hu hδ
  obtain ⟨b,T,C,G,U,V,hf⟩ := hv
  refine ⟨⟨r,s,b,T,i,hi.min⟩,⟨A,D,H,C,G,P,Q,R,U,V⟩,?_⟩
  simp only [assemble,connect,Guard.spec_wrap]
  refine ⟨⟨hA,hD,hH⟩,by omega,ha,RunnerPlan.Valid.mono hd (by omega),
    RunnerPlan.Valid.mono hh (by omega),?_⟩
  exact fun d m hg => hf d m ((Nat.mul_le_mul_right _ (by omega)).trans hg)

end Rank2.Device.Pivot
