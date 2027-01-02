import NR15.Root.Pipe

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
variable (w : Places R V r)
include w

theorem Places.back (p : P ⊆ R) : plus r P \ plus r V = P \ V := by
  ext i
  rw [mem_sdiff,mem_sdiff]
  refine ⟨fun h => ⟨?_,fun m => h.2 (more m)⟩,fun h =>
    ⟨more h.1,fun m => h.2 ((w.real w.sub (p h.1)).mp m)⟩⟩
  exact (w.real p (mem_sdiff.mp (w.sdiff.subset
    (mem_sdiff.mpr ⟨mono p h.1,h.2⟩))).1).mp h.1

theorem Places.order (p : P ⊆ R) (q : Q ⊆ R) :
    Covers (plus r P) (plus r Q) ↔ Covers P Q := by
  constructor
  · intro h i u n
    obtain ⟨j,b,c,d⟩ := h i (more u) (fun y => n ((w.real p (q u)).mp y))
    rcases mem_plus.mp b with z|⟨k,t,rfl⟩
    · exact ⟨_,z,fun e => c (more e),d⟩
    refine ⟨_,t,fun e => c (lift e),lt_of_not_ge ?_⟩
    intro e
    rcases e.eq_or_lt with e|e
    · exact c (lift (e.symm ▸ u))
    have a := w.gap _ (p t) _ (q u) e d.le
    exact c (mem_plus.mpr (.inr ⟨_,u,a⟩))
  intro h i a b
  rcases mem_plus.mp a with m|⟨k,t,rfl⟩
  · obtain ⟨j,v,n,d⟩ := h _ m (fun z => b (more z))
    exact ⟨_,more v,fun z => n ((w.real q (p v)).mp z),d⟩
  obtain ⟨j,v,n,d⟩ := h _ t (fun z => b (lift z))
  exact ⟨_,more v,fun z => n ((w.real q (p v)).mp z),
    lt_of_not_ge fun e => b (mem_plus.mpr (.inr ⟨_,v,w.gap _ (q t) _ (p v) d e⟩))⟩

theorem Places.pick (p : P ⊆ R) (h : Set.InjOn r P)
    (a : Flow R r c d) (y : Col F) :
    DP.read (plus r P) y d = DP.read P (y ∘ r) c := by
  have eq : DP.read (P.image r) y d = DP.read P (y ∘ r) c := by
    rw [DP.read,sum_image h]
    exact sum_congr rfl (fun i m => by rw [a.copy _ (p m)]; rfl)
  rw [← eq]
  refine (sum_subset (show P.image r ⊆ plus r P from subset_union_right)
    fun i u n => ?_).symm
  have m := (mem_union.mp u).resolve_right n
  rw [a.blank i (p m) (fun z => n (mem_image.mpr ⟨_,m,z⟩)),mul_zero]

theorem Places.unit (p : P ⊆ R) (h : Set.InjOn r P)
    (a : Pulse R r (r i) d) (y : Col F) (m : i ∈ P) :
    DP.read (plus r P) y d = y i := by
  rw [DP.read,sum_eq_single_of_mem _ (more m : i ∈ plus r P),a.one _ (p m),ite_eq_left rfl,mul_one]
  intro j z n
  rcases mem_plus.mp z with u|⟨k,t,rfl⟩
  · rw [a.one _ (p u),ite_eq_right (fun e => n (h u m e)),mul_zero]
  rw [a.blank _ (p t),mul_zero]

end NR15.Root.Pipe
