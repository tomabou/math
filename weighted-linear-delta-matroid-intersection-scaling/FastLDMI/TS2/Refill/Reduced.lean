import FastLDMI.TS2.Refill.Star

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

structure Reduced (s : Slots V) (h : V) (R : Finset V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K) (β : Matrix V V K)
    (e : Fin m → V) (π : V → Fin m) (t : Slots (Fin m)) (k : Fin m)
    (Y : Record (Fin m) K) : Prop extends Skeleton s h R w B f β where
  scope : Scope e s t (Core s h R)
  inv : Function.LeftInverse π e
  chosen : Optimal t (w ∘ e) (B.submatrix e e) (f ∘ e) univ k Y

namespace Reduced
variable (z : Reduced s h R w B f β e π t k Y)
include z

theorem best : Optimal s w B f (Core s h R) (e k) (raised e π Y) :=
  Projection.optimal z.scope z.inv z.chosen

theorem lookup (i) (m : i ∈ Core s h R) : e (π i) = i := by
  obtain ⟨j,rfl⟩ := z.scope.mem.mp m
  rw [z.inv j]

theorem sheet (r) (m : r ∈ R) (j : Fin _) :
    (raised e π Y).vector (e j) r = Y.vector j (π r) := by
  change lift e (Y.vector (π (e j))) r = _
  rw [z.inv j,←z.lookup r (mem_union_right _ m),lift_here z.scope.inj,z.inv]

theorem price (j : Fin _) :
    Compress.score w ((raised e π Y).pick (e j)) = Compress.score (w ∘ e) (Y.pick j) := by
  change Compress.score w ((Y.pick (π (e j))).image e) = _
  rw [z.inv j,z.scope.price]

theorem output (a : Axis (Fin m)) (n : r ∈ R) (l : p ∉ Core s h R) :
    Top s h w B f ((star a Y (w ∘ e) (π r)).val.image e) := by
  obtain ⟨J,u,b⟩ := z.active l
  obtain ⟨i,d,v,_⟩ := z.tap z.best n u b
  obtain ⟨j,x,rfl⟩ := mem_image.mp d
  rw [z.sheet _ n] at v
  obtain ⟨o,k,y⟩ := highest (Y:=Y) (q:=π r) a ⟨j,x,v⟩ (w ∘ e)
  let t := (peak a Y (w ∘ e) (π r)).val
  have g : (raised e π Y).vector (e t) r ≠ 0 := by rw [z.sheet _ n];exact k
  have h' (i) (d : i ∈ (raised e π Y).indices) (a : (raised e π Y).vector i r ≠ 0) :
      Compress.score w ((raised e π Y).pick i) ≤ Compress.score w ((raised e π Y).pick (e t)) := by
    obtain ⟨j,m,rfl⟩ := mem_image.mp d
    rw [z.sheet _ n] at a
    rw [z.price,z.price]
    exact y j m a
  have t' := z.top z.best n (mem_image_of_mem e o) g h'
  rw [star_val,image_erase z.scope.inj,z.lookup r (mem_union_right _ n)]
  change Top s h w B f (((Y.pick (π (e t))).image e).erase r) at t'
  rw [z.inv t] at t'
  exact t'

end Reduced

end Refill

end
end FastLDMI.TS2
