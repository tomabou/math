import FastLDMI.TS2.Compress.Rim
import FastLDMI.TS2.Compress.Repair

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {β X : Matrix V V K}

structure Skeleton (s : Slots V) (h : V) (R : Finset V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K) (β : Matrix V V K) : Prop extends s.Total B f where
  fixedAt : s.hub h = h
  fresh : ∀ i ∈ R, i ∉ Rim s h
  live : ∀ p ∉ Core s h R, R.Nonempty
  build : ∀ p ∉ Core s h R, Rebuild B (Rim s h) f p R (β p)
  cost : ∀ p ∉ Core s h R, ∀ r ∈ R, β p r ≠ 0 → w p ≤ w r

theorem peel (u : Distinct s.hub d) (k : p ∈ d) (l : p ∉ Rim s h) :
    ∃ J, Wing s h J ∧ d = insert p J := by
  obtain ⟨i,g⟩ := distinct_iff.mp u
  have w : Wing s h (d.erase p) := by
    refine ⟨distinct_iff.mpr ⟨i.mono (by exact_mod_cast erase_subset p d),
      fun j m a => g j (mem_erase.mp m).2 (mem_erase.mp a).2⟩,?_⟩
    intro j m e
    exact (mem_erase.mp m).1 (i (mem_erase.mp m).2 k (e.trans (off_rim.mp l).1.symm))
  exact ⟨_,w,(insert_erase k).symm⟩

theorem unit_mem (u : s.Valid) (p0 : p ∉ Rim s h) (c : s.Success B f d (unitVec K p)) :
    p ∈ d := by
  rcases spread_mem.mp (testMem (pairProbe.mp c).2) with ⟨j,_,rfl⟩|m
  · exact (p0 (mem_rim.mpr (by rw [u.fixed]; exact ne_or_eq ..))).elim
  exact m

namespace Skeleton
variable (u : Skeleton s h R w B f β)
include u

theorem localize (m : Wing s h J) (l : p ∉ Core s h R) :
    Rebuild B (room s h J) f p R (β p) := by
  have k := u.build p l
  exact ⟨k.source,fun j g => k.row _ (m.room u.toValid g)⟩

theorem active (l : p ∉ Core s h R) :
    ∃ J, Wing s h J ∧ Wide B (room s h J) f := by
  have n : ¬ ∃ c : K, unitVec K p = c • f := by
    rintro ⟨c,v⟩
    have hv : (1:K) = c * f p := by simpa using congrFun v p
    have hz (i) (m : i ∈ R) : c * f i = 0 := by
      have pi : i ≠ p := fun z => (off_core.mp l).2 (z ▸ m)
      simpa [pi] using (congrFun v i).symm
    rw [(u.build p l).source,mul_sum,
      sum_eq_zero (fun i m => show c * (β p i * f i) = 0 by rw [mul_left_comm,hz i m,mul_zero])] at hv
    exact one_ne_zero hv
  obtain ⟨d,t,a⟩ := u.detect n
  have m := (off_core.mp l).1
  obtain ⟨J,g,rfl⟩ := peel t.2 (unit_mem u.toValid m a) m
  exact ⟨J,g,(unit_iff u.alt (fun i => m (g.room u.toValid i))).mp
    ((g.split u.toValid m).mp a)⟩

theorem alone (m : Wing s h J) (l : p ∉ Core s h R)
    (n : ∀ r ∈ R, β p r ≠ 0 → ¬s.Success B f (insert r J) y) :
    s.Success B f (insert p J) y ↔ Wide B (room s h J) f ∧ drift p R (β p) y ≠ 0 := by
  have t := (off_core.mp l).1
  rw [m.split u.toValid t]
  exact (u.localize m l).alone u.alt (fun i => t (m.room u.toValid i))
    (fun r k z v => n r k z ((m.split u.toValid (u.fresh r k)).mpr v))

end Skeleton

end Compress

end
end FastLDMI.TS2
