import Rank2.Forest.LocalStrip
import Rank2.Forest.With
import Rank2.Forest.TotalTest

/-!
# Batched extraction of actual exterior columns
A single strip suffices for the complete family. This also covers
tests coming from the final comparison in a retry.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.StripTest
open Internal Circuit Palette Component Micro Code
open scoped Classical

variable {m p w h : ℕ} {K I : Type} [Field K] [Fintype I] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {P : Board m p K} {g : Gauge K} {x : A K} {a : Fin m → K}
    {q : Depot A m (Channel p) Unit} {e : I → StripTest m p}
    {pay : ℕ → ℕ}

def region (e : I → StripTest m p) : Support m :=
  areas (fun i => pairMask (e i).i (e i).j) Finset.univ.toList

theorem region_size (e : I → StripTest m p) :
    count (region e) ≤ 2*Fintype.card I := by
  have he := areas_bound (fun i => pairMask (e i).i (e i).j)
    (l := Finset.univ.toList) (fun _ _ => pair_count ..)
  rwa [Finset.length_toList,Finset.card_univ] at he

theorem axes_in (e : I → StripTest m p) (i : I) (j : Fin 2) :
    region e (axes (e i).i (e i).j j) = true := by
  refine areas_iff.mpr ⟨i,by simp,?_⟩
  unfold Micro.axes
  split <;> simp [pairMask]

def rowMap (e : I → StripTest m p) (i : I) (j : Fin 2) :=
  Component.locate (points_cover (region e)) _ (axes_in e i j)

theorem rowMap_ok (e : I → StripTest m p) (i : I) :
    (points (region e)) ∘ rowMap e i = axes (e i).i (e i).j := by
  ext j
  simp [rowMap]

abbrev Reg (A : Wire) (e : I → StripTest m p) :=
  Both A (Strips m (count (region e)) (Channel p))

def east (A : Wire) (e : I → StripTest m p) :
    Bank (Reg A e) (Line (count (region e))) (East m (Channel p)) :=
  Code.get (.seq .snd .snd)

def recover (q : Depot A m (Channel p) Unit) (e : I → StripTest m p) :
    Select A (I → Fin p × Fin p) :=
  .aux (q.showAt (region e))
    (Flow.assured fun i => (e i).code.select
      (access (east A e) (points (region e)) (rowMap e i)))

theorem recovered [DecidableEq K]
    (hq : Delayed g q x (Board.place C R v u) a w h pay)
    (hh : 2 ≤ h) (he : ∀ i, (e i).Valid (Board.place C R v u)) :
    Selects g (recover q e) x (fun r => ∀ i, (e i).Actual (Board.place C R v u) (r i))
      (pay (count (region e)) + Fintype.card I * cost p 4) (testH h) := by
  let σ := points (region e)
  let P := Board.place C R v u
  have hn : Delivers g (east A e) (x,strips P σ) (P.rightStrip σ) 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hq.measured.east _)
  have hb := Selects.assured
    (F := fun i => (e i).code.select (access (east A e) σ (rowMap e i)))
    (v := fun _ => cost p 4) (U := fun i => (e i).Actual P)
    (fun i => local_ok hn (he i) (rowMap_ok _ i) hh)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  exact (Selects.aux (hq.get _) hb).weaken le_rfl (by unfold testH; omega)

end Rank2.Forest.StripTest
