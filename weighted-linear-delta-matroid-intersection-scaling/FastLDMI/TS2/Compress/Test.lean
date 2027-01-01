import FastLDMI.Global.Finder.Total
import FastLDMI.Ports.Pack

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

theorem altProbe (g : Alt B) (f y : V → K) : Alt (probes B f y) := by
  constructor
  · rintro (i|i)
    · rfl
    · simp [probes,g.diag]
  · rintro (i|i) (j|j)
    · simp [probes]
    · simp [probes]
    · simp [probes]
    · simp only [probes,neg_neg]
      rw [g.skew i j,neg_neg]

theorem pairProbe : s.Success B f d y ↔
    Distinct s.hub d ∧ KernelTest B (spread s.hub d) f y := by
  rw [Slots.Success,←probes_reg]
  have z : probes (s.pair B) (f ∘ Star.pointer s.hub) (y ∘ Star.pointer s.hub) =
      Star.duplicate s.hub B f y := by
    funext i j
    rcases i with (_|_)|i <;> rcases j with (_|_)|j <;> rfl
  rw [z,←show axes (univ : Finset Bool) d = univ.disjSum (d.disjSum d) from rfl,pack_probes, packed,probes_reg]

theorem probeCongr (u : ∀ j ∈ t, x j = y j) :
    KernelTest B t f x ↔ KernelTest B t f y := by
  rw [←probes_reg,←probes_reg]
  apply reg_congr
  rintro ((_ | _) | i) m ((_ | _) | j) n <;> try rfl
  · simp [probes,target,u j (inr_mem_disjSum.mp n)]
  · simp [probes,target,u i (inr_mem_disjSum.mp m)]

theorem testMem (v : KernelTest B t f (unitVec K i)) : i ∈ t := by
  by_contra q
  apply (one_ne_zero : (1:K) ≠ 0)
  exact (v 0 0 1 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun j u => by simp [show j ≠ i from fun e => q (e ▸ u)])).2.2

def Wide (B : Matrix V V K) (t : Finset V) (f : V → K) :=
  Reg (probes B f 0) ((univ.disjSum t).erase (inl true))

theorem wide_iff (y : V → K) :
    Wide B t f ↔ Reg (probes B f y) ((univ.disjSum t).erase (inl true)) := by
  apply reg_congr
  rintro ((_ | _) | i) m ((_ | _) | j) n <;> first | rfl | simp at m n

def Halo (t : Finset V) : Finset (Bool ⊕ V) := univ.disjSum t

theorem kernel_iff :
    KernelTest B (insert p t) f y ↔ Reg (probes B f y) (insert (inr p) (Halo t)) := by
  rw [←probes_reg]
  suffices u : (univ : Finset Bool).disjSum (insert p t) = insert (inr p) (Halo t) by
    rw [u]
  ext (i|i) <;> simp [Halo]

end Compress

end
end FastLDMI.TS2
