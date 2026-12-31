import Rank2.Device.Batch.Border
import Rank2.OnlineBatch.Speed

/-! The large-gap compiler. The certificate merely relates a logical
specification to the supplied finite data. It is erased, as are the
descriptions of the idealized search and all quantification over sizes.
No routine of variable dimension is an input of this compiler. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Device.Batch
open Online Online.Batch
variable {X : Type}

/-- The witness is a proof, not a runtime schedule. -/
structure Recipe (mk : X → Boundary) where
  key : X
  Q : ℕ
  l : ℕ
  merge : Table
  valid : ∃ s : Schedule Q l, Realized s (mk key).f.spec merge.target.spec

namespace Recipe
variable {mk : X → Boundary} {Q l : ℕ}

def schedule (x : Recipe mk) : Guard (Schedule x.Q x.l) :=
  Guard.wrap x.valid.choose

theorem realizes (x : Recipe mk) :
    Realized x.schedule.spec (mk x.key).f.spec x.merge.target.spec := by
  rw [schedule,Guard.spec_wrap]
  exact x.valid.choose_spec

@[noinline,nospecialize] def install (w : Boundary) (t : Table)
    (s : Guard (Schedule Q l)) (h : Realized s.spec w.f.spec t.target.spec) :
    Routine where
  f := Guard.wrap s.spec.plan
  c := multiplier Q (w.c+512)
  a := 39
  run := by
    rw [Guard.spec_wrap]
    exact (Online.Batch.realize s w.f t.target h w.run t.execute).run

end Recipe

@[noinline,nospecialize] def compile (mk : X → Boundary) (x : Recipe mk) : Routine :=
  Recipe.install (mk x.key) x.merge x.schedule x.realizes

theorem certified (mk : X → Boundary) (x : Recipe mk) {ε : ℝ} (he : 0 ≤ ε) :
    Online.Batch (compile mk x).f.spec ε := by
  change Online.Batch (Guard.wrap x.schedule.spec.plan).spec ε
  rw [Guard.spec_wrap]
  exact x.schedule.spec.timed he

theorem recipes {mk : X → Boundary} (h : Borders mk) : Nonempty (Recipe mk) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := Table.admits (by norm_num : 0 < (1:ℝ)/4)
  obtain ⟨Q,l,s,hs⟩ := Online.Batch.planned Reach.structure_proof hx hy
  exact ⟨⟨x,Q,l,y,s,hs⟩⟩

theorem begins {mk : X → Boundary} (h : Borders mk) : Begins (compile mk) := by
  obtain ⟨x⟩ := recipes h
  exact fun _ hε => ⟨x,certified mk x hε.le⟩

end Rank2.Device.Batch
