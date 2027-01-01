import FastLDMI.Coast.Tail

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}
open Star
namespace Tail
variable (w : Tail h q B p H s)
include w


theorem line (n : i ∈ H) (b : i ≠ p) : Signal B {p,i} (unitVec K i) (unitVec K p) := by
  intro r
  rw [(w.twin n b).rep,wedge_dot]
  simp [b.symm,b]

theorem cross (n : i ∈ H) : Cross B {p,i} s (unitVec K i) (B i) := by
  refine ⟨w.sep.mono_left (w.pair n),?_⟩
  intro j m l a
  by_cases y : i = j
  · subst j; simp
  have h := (mem_insert.mp m).resolve_right (fun z => y (mem_singleton.mp z).symm)
  rw [delta,if_neg y,zero_mul,h]
  exact w.quiet _ (mem_union_right _ a)

theorem wedge (n : i ∈ H) (b : i ≠ p) (k : Real h s t) :
    Twin B ({p,i} ∪ t) (unitVec K p) (echo B t (B i)) := by
  have u := k.broken w.calm_side
  refine ⟨unit_supp _ (by simp),(u.flat _).1.1.mono subset_union_right,?_⟩
  exact ((w.cross n).restrict Subset.rfl k.sub).mix (w.broken n b) u
    (w.line n b) (u.signal _)

theorem append (n : i ∈ H) (b : i ≠ p) (m : t ⊆ s) (k : Shape h t) :
    Real h (H ∪ s) ({p,i} ∪ t) :=
  ⟨union_subset_union (w.pair n) m,
    combine w.calm_side.whole w.sep (w.pair n) (w.legal n b) m k,by simp⟩

theorem pack (k : Real h (H ∪ s) t) (e : ¬Disjoint t H) :
    ∃ i ∈ H, i ≠ p ∧ t = {p,i} ∪ (t ∩ s) := by
  obtain ⟨v,m,l⟩ := not_disjoint_iff.mp e
  have z := (w.fiber v).mp l
  obtain ⟨a,i,⟨b,r,u⟩,y⟩ := k.legal v m
  rw [z] at a r
  refine ⟨_,(w.fiber i).mpr r,fun e => u (r.trans e.symm),?_⟩
  apply le_antisymm _ (union_subset (insert_subset a (singleton_subset_iff.mpr b))
    inter_subset_left)
  intro j g
  rcases mem_union.mp (k.sub g) with d|d
  · have p := (w.fiber j).mp d
    apply mem_union_left
    apply mem_insert.mpr
    by_cases h : h j = j
    · exact .inl (h.symm.trans p)
    exact .inr (mem_singleton.mpr (y _ ⟨g,p.trans z.symm,h⟩))
  exact mem_union_right _ (mem_inter.mpr ⟨g,d⟩)


end Tail
end
end FastLDMI.Coast
