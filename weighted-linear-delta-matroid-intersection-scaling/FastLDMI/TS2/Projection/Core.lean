import FastLDMI.TS2.Projection.Raised
import FastLDMI.TS2.Compress.Score

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

variable {u : Record U K}

def project (s : Slots V) (e : U → V) (π : V → U) := π ∘ s.hub ∘ e

theorem core (a : s.Valid) (p : Function.LeftInverse π e)
    (u : univ.image e = Core s h R) :
    Scope e s (slots (project s e π)) (Core s h R) := by
  refine ⟨p.injective,u,?_,rfl⟩
  intro j
  have y : s.hub (e j) ∈ univ.image e := by
    rw [u]
    exact mem_union_left _ (mem_rim.mpr (by rw [a.fixed];exact ne_or_eq ..))
  obtain ⟨k,_,v⟩ := mem_image.mp y
  change e (π (s.hub (e j))) = _
  rw [←v,p k]

structure Limit (s : Slots V) (w : V → ℕ) (n : ℕ) : Prop where
  single : ∀ i, w i ≤ n
  sum : ∀ D, Distinct s.hub D → score w D ≤ n

theorem height (a : s.Valid) (g : s.usable = univ) :
    Limit s s.height (Fintype.card V) :=
  ⟨fun i => (pool_max a (by rw [g];exact mem_univ i)).trans (card_le_univ _),
    fun _ b => score_max a ⟨by rw [g];exact subset_univ _,b⟩⟩

theorem blank (s : Slots V) (n : ℕ) : Limit s 0 n := by
  constructor <;> simp [Compress.score]

theorem Limit.enter {n : ℕ} (a : Limit s w n) (z : Scope e s t D) :
    Limit t (w ∘ e) n :=
  ⟨fun _ => a.single _, fun _ u => (z.price ..).ge.trans (a.sum _ (z.distinct.mp u))⟩

theorem Limit.widen {n m : ℕ} (a : Limit s w n) (b : n ≤ m) : Limit s w m :=
  ⟨fun _ => (a.single _).trans b,fun _ u => (a.sum _ u).trans b⟩

end Projection

end
end FastLDMI.TS2
