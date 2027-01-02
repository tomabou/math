import NR15.Root.PipeHit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
variable (w : Tried R V r A B a b c d)
include w

theorem Tried.down (s : Q ⊆ plus r R) (q : Pair (plus r V) B c d Q) :
    Pair V A a b (Q ∩ R) := by
  let P := Q ∩ R
  have p : P ⊆ R := inter_subset_right
  have h : Set.InjOn r P := by simpa [P] using w.unique q
  have u : Pair (plus r V) B c d (plus r P) := by
    rw [show plus r P = _ from w.matching s q]
    exact q
  refine ⟨(congrArg card (w.back p)).symm.trans u.two,?_⟩
  intro x y z t
  have v := u.inject (moved P r x) ?_ ((w.pick_moved p h w.left _).trans z)
    ((w.pick_moved p h w.right _).trans t)
  · exact fun i m => (moved_at h x m).symm.trans (v _ (lift m))
  intro j m
  obtain ⟨e,g⟩ := mem_inter.mp m
  by_cases n : j ∈ R
  · have f := (w.real w.sub n).mp g
    exact (w.pick_moved p h (w.flow _ f) _).trans (y _ (mem_inter.mpr ⟨(w.real p n).mp e,f⟩))
  obtain ⟨i,c,rfl⟩ := (mem_plus.mp e).resolve_left (fun u => n (p u))
  have a₀ : r i ≠ i := fun e => n (e.symm ▸ p c)
  rw [w.unit p h (w.wire _ (w.transit _ (p c) a₀) a₀) _ c]
  exact w.moved_off p (p c) a₀

theorem Tried.best (s : Best (plus r R) (Pair (plus r V) B c d) Q) :
    Best R (Pair V A a b) (Q ∩ R) := by
  refine ⟨inter_subset_right,w.down s.sub s.ok,?_⟩
  intro P p q
  apply (w.order inter_subset_right p).mp
  rw [w.matching s.sub s.ok]
  exact s.top _ (mono p) (w.up p q)

theorem Tried.raised (s : Best R (Pair V A a b) P) :
    Best (plus r R) (Pair (plus r V) B c d) (plus r P) := by
  refine ⟨mono s.sub,w.up s.sub s.ok,?_⟩
  intro Q m n
  have d := s.top _ inter_subset_right (w.down m n)
  rw [← w.matching m n]
  exact (w.order s.sub inter_subset_right).mpr d

end NR15.Root.Pipe
