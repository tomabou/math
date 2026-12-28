import GMP.Local.Patch

/-!
# A local representative for a label
-/

namespace GMP.Local

open GMP.Search GMP.Panels UMP.HI UMP.HI.Config Finset
open UMP.HI.Reverse UMP.Frozen GMP.Panels.Harmonic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit} {P : V → Prop}

open scoped Classical

open GMP.Search.Ordered.Input

theorem restore {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {p : Change.PhysicalMap n m}
    (run : Change.Lineage A s t p) : Restore t p := by
  induction run with
  | start =>
    intro _ _ _ _
    exact ⟨0,fun _ e => (e rfl).elim,fun _ e => (notMem_empty _ e).elim⟩
  | plain prev ok old disc post ih => exact ih.stable rfl rfl (disc.plain old).mono
  | both prev ok old disc post ih =>
    exact ih.patch disc.insertion old rfl (Charted.tips ok)
  | reuse prev ok old scan found diff post ih =>
    exact ih.stable rfl rfl (Physical.reuse old _ _ _ _).mono
  | insert prev ok old scan found arm post ih =>
    have bank : (config A s).Bank := setup_bank (by omega)
    exact ih.patch (Physical.arm bank scan found arm) old rfl (Charted.tips ok)

end GMP.Local

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem represented (run : Change.Lineage G.matrix s t h.code)
    {P : Node n m → Prop} (sub : Local.Closed t P) (mem : P x)
    (live : ∀ y, P y → h.major y ∨ OnDummy t y) :
    ∃ C, h.Carrier C ∧ h.Killed C ∧ h.coefficients C = glyph (h.code x) ∧
      ∀ y, C y ≠ 0 → P y := by
  obtain ⟨E,ok,test⟩ := restore run P sub x mem
  have region (y) (nz : (atom x + E) y ≠ 0) : P y := by
    by_cases on : x = y
    · exact on ▸ mem
    exact (ok _ (show E y ≠ 0 from fun off => nz (by simp [atom,on,off]))).2.2
  refine ⟨atom x + E,fun y nz => live _ (region _ nz),?_,?_,region⟩
  · intro e me
    rw [face_add,face_atom,test e me,CharTwo.add_self_eq_zero]
  funext v
  have zero (y) (_ : y ∈ (@univ (Node n m) _)) : E y * glyph (h.code y) v = 0 := by
    by_cases off : E y = 0
    · simp [off]
    rw [(ok _ off).2.1]
    exact mul_zero _
  simp only [coefficients,Pi.add_apply,add_mul,sum_add_distrib,sum_eq_zero zero,add_zero]
  simp [atom]

end GMP.Panels.FrozenChart
