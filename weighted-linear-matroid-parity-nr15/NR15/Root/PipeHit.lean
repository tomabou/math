import NR15.Root.PipePush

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

variable (s : Q ⊆ plus r R) (q : Pair (plus r V) B c d Q)
include s q

omit s in
theorem Tried.hit (m : i ∈ Q ∩ R) : r i ∈ Q := by
  obtain ⟨p,n⟩ := mem_inter.mp m
  by_contra t
  have e : r i ≠ i := fun h => t (h.symm ▸ p)
  have z (j) (h : j ∈ Q ∩ plus r V) : B j i = 0 := by
    obtain ⟨u,l⟩ := mem_inter.mp h
    rcases mem_plus.mp l with v|⟨k,v,rfl⟩
    · exact (w.flow _ v).blank _ n e
    by_cases a : r k = k
    · rw [a]
      exact (w.flow _ v).blank _ n e
    rw [(w.wire _ v a).one _ n,ite_eq_right (fun x : r i = r k => t (x.symm ▸ u))]
  have h := q.inject (Pi.single i 1)
    (fun j a => (read_single p _).trans (z _ a))
    ((read_single p _).trans (w.left.blank _ n e))
    ((read_single p _).trans (w.right.blank _ n e)) _ p
  exact one_ne_zero (by simpa using h : (1:F) = 0)

theorem Tried.matching : plus r (Q ∩ R) = Q := by
  ext i
  rw [mem_plus]
  refine ⟨fun m => m.elim (fun h => (mem_inter.mp h).1) ?_,?_⟩
  · rintro ⟨j,h,rfl⟩
    exact w.hit q h
  intro m
  by_cases e : i ∈ R
  · exact .inl (mem_inter.mpr ⟨m,e⟩)
  obtain ⟨j,t,rfl⟩ := (mem_plus.mp (s m)).resolve_left e
  have n : r j ≠ j := fun z => e (z.symm ▸ t)
  have f := w.transit _ t n
  have d := w.wire _ f n
  obtain ⟨k,u,v⟩ := Relay.present q (mem_inter.mpr ⟨m,lift f⟩)
  rcases mem_plus.mp (s u) with a|⟨k',a,rfl⟩
  · exact .inr ⟨k,mem_inter.mpr ⟨u,a⟩,by_contra fun z => v ((d.one _ a).trans (ite_eq_right z))⟩
  exact (v (d.blank _ a)).elim


omit s in
theorem Tried.unique : Set.InjOn r (Q ∩ R) := by
  intro i h j g e
  obtain ⟨p,n⟩ := h
  obtain ⟨p',n'⟩ := g
  by_cases l : r i = i
  · by_cases t : r j = j
    · exact l.symm.trans (e.trans t)
    exact (w.free _ n' t ((e.symm.trans l).symm ▸ n)).elim
  have t : r j ≠ j := fun m => w.free _ n l ((e.trans m).symm ▸ n')
  have same {x y : Col F} (a : Flow R r x y) :
      y i = y j := (a.blank _ n l).trans (a.blank _ n' t).symm
  refine Relay.distinct_row q p p' ?_ (same w.left) (same w.right)
  intro k z
  rcases mem_plus.mp (mem_inter.mp z).2 with u|⟨a,u,rfl⟩
  · exact same (w.flow _ u)
  by_cases v : r a = a
  · rw [v]
    exact same (w.flow _ u)
  rw [(w.wire _ u v).one _ n,(w.wire _ u v).one _ n',e]

end NR15.Root.Pipe
