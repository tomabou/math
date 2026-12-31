import Rank2.UniformForest.InboxCheck
import Rank2.UniformForest.GuardLane
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

structure Movement (s : Lane m p) where
  source : Guard (Departure s)
  anchors : Fin m → Fin 2
  matched : anchors = source.spec.anchors
  mail : Exterior.Mail m p
  holds : Exterior.Holds source.spec.flight.ledger mail
  legal : source.spec.legal
  road : Road m
  fits : road.Fits source.spec.flight.scope
  mask : Support m
  scope : mask = source.spec.flight.scope
  changes : Flags s.Y source.spec.flight.changes
  last : ℕ
  actual : last = source.spec.flight.scale

namespace Movement

noncomputable def view (v : Movement s) := v.source.spec

@[macro_inline] def build (z : Support m) : Run (Road m) :=
  let u := fill fun i => Run.step (Catalog.mark (z i)) 32
  let v := Slots.build u.val
  ⟨⟨1,v.val,0,(Slots.build_ok u.val).val.2⟩,
    u.work+v.work+16,max u.peak v.peak⟩

theorem built (z : Support m) :
    Post (build z) (Catalog.charge m) 0 (fun r => r.Fits z) := by
  let f := fun i => Run.step (Catalog.mark (z i)) 32
  have hu := fill_ok (n:=m) (f:=f) (w:=32) (b:=0) (P:=fun i x => x=Catalog.mark (z i))
    fun _ => ⟨rfl,le_rfl,le_rfl⟩
  have hv := Slots.build_ok (fill f).val
  refine ⟨?_,?_,max_le hu.peak hv.peak⟩
  · intro i
    change (Slots.build (fill f).val).val.owners.get i = some (0 : Fin 1) ↔ _
    rw [hv.val.1,hu.val]
    cases h : z i <;> simp [Catalog.mark]
  · exact Nat.add_le_add_right (Nat.add_le_add hu.work hv.work) _


end Movement
end Rank2.UniformForest.Interior
