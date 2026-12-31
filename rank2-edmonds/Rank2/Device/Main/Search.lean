import Rank2.Device.Local.Compiler
import Rank2.Device.Batch.Compiler
import Rank2.Device.Phase.Done
import Rank2.OnlineMeso.Chain

/-! The three consecutive portions of the main search use fixed
configurations. Their logical plans are erased at the composition point. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace Rank2.Device
open Online OnlineMeso
variable {X : Type}

@[noinline,nospecialize] def join (u v : Routine) : Routine :=
  ⟨Guard.wrap (thenDo u.f.spec v.f.spec),max u.c v.c,u.a+v.a+32,
    by rw [Guard.spec_wrap]; exact joinRun u.f v.f u.run v.run⟩

theorem join_eq (u v : Routine) :
    (join u v).f.spec = thenDo u.f.spec v.f.spec := Guard.spec_wrap _

structure Search (mk : X → Resources) where
  initial : Batch.Recipe (Batch.border (Phase.start mk))
  localStage : Pivot.Recipe (Phase.localRun mk) (Batch.border (Phase.start mk))
  finish : Phase.Finish X

@[noinline,nospecialize] def search (mk : X → Resources) (s : Search mk) : Routine :=
  let b := Batch.border (Phase.start mk)
  join (join (Batch.compile b s.initial) (Pivot.compile (Phase.localRun mk) b s.localStage))
    (Phase.finish mk s.finish)

theorem searches {mk : X → Resources} (hu : Supplies mk) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Search mk, Rated (search mk s).f.spec (fun m => 2*m) (fun _ => 0)
      (599/200+ε) := by
  have hb := Batch.borders (Phase.restarts hu)
  obtain ⟨s,B,hs⟩ := Batch.begins hb ε hε
  obtain ⟨p,A,hp⟩ := Pivot.advances (Phase.serves hu) hb ε hε B
  obtain ⟨u,hf⟩ := Phase.finishes hu ε hε A
  refine ⟨⟨s,p,u⟩,?_⟩
  simp only [search,join_eq]
  exact thenRate (thenRate hs hp) hf

end Rank2.Device
