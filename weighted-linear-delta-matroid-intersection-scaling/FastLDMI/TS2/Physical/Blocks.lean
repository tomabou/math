import FastLDMI.TS2.Physical.Ready
import FastLDMI.TS2.Chip.Skeleton

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Physical

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {mode : Bool} {s : Slots U}

theorem Ready.off (z : Ready mode P C x L X) : Contained C X :=
  fun i a j b => (z i a).off i ⟨a,rfl⟩ j (fun t => b t.1)

theorem Ready.blocks (d : Ready mode P C x L X) (v : Span C e)
    (f : Frame X x e s) {i j : U} (b : s.hub i ≠ s.hub j) :
    e j ∉ X.output (e i) ∧ X.grade (e i) (e j) = 0 := by
  have a := (d _ (v.mem i)).off _ ⟨v.mem i,rfl⟩ (e j)
    (fun t => b (v.inj (by rw [f.hub,f.hub,t.2])))
  exact ⟨a.1,a.2.2.2⟩

theorem Ready.hub (d : Ready mode P C x L X) (v : Span C e)
    (f : Frame X x e s) (w : s.hub b = b) {j : U} (r : j ≠ b) :
    X.grade (e b) (e j) = 0 := by
  classical
  by_cases z : s.hub b = s.hub j
  · let H := region C x.m (x.m (e b))
    let u : Subtype H := ⟨e b,v.mem b,rfl⟩
    let y : Subtype H := ⟨e j,v.mem j,by rw [← f.hub,← f.hub,z]⟩
    have u₀ : u.val = x.m (e b) := by rw [← f.hub,w]
    have p : y ≠ u := fun h => r (v.inj (congrArg Subtype.val h))
    have a := (d _ (v.mem b)).board (Span.subtype H) (k:=u) u₀
    have q := congrFun a.unit y
    rw [show Star.unitVec K u y = 0 by simp [Star.unitVec,Star.delta,p,Ne.symm p]] at q
    exact q
  exact (d.blocks v f z).2

open Compress
theorem Ready.side (d : Ready mode P C x L X) (v : Span C e)
    (f : Frame X x e s) (w : s.hub b = b) {i j : U}
    (m : i ∈ Rim s b) (n : j ∉ Rim s b) : X.grade (e i) (e j) = 0 := by
  obtain ⟨a,c⟩ := off_rim.mp n
  rcases mem_rim.mp m with u | rfl
  · exact (d.blocks v f (fun h => u (h.trans a))).2
  exact d.hub v f w c

end Physical

end
end FastLDMI.TS2
