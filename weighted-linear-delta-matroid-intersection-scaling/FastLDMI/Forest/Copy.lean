import FastLDMI.Forest.Exact

/-!
# A matrix on prescribed terminals and a copy of every hub per arm

There can be unused dummy pairs. Their two columns in the matrix
coincide and hence no regular support selects them.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Port
open Star
variable {U V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype I] [DecidableEq I] {m : V → V} {l : U → V} {t : Finset U} {d : Finset V}

def route (l : U → V) (m : V → V) : Axes U V → V := Sum.elim l (pointer m)
def copy (l : U → V) (m : V → V) (B : Matrix V V K) := B.submatrix (route l m) (route l m)

structure Isolated (l : U → V) (t : Finset U) (m : V → V) : Prop where
  inj : Set.InjOn l ↑t
  fix : ∀ i ∈ t, m (l i) = l i
  only : ∀ i ∈ t, ∀ j, m j = l i → j = l i

omit [Fintype U] [Fintype V] in
theorem route_image (l : U → V) (t : Finset U) (m : V → V) (d : Finset V) :
    (axes t d).image (route l m) = spread m d ∪ t.image l := by
  ext j; simp only [mem_image,mem_union,spread,axes,Sum.exists,inl_mem_disjSum,
    inr_mem_disjSum,route,Sum.elim_inl,Sum.elim_inr]
  exact or_comm

omit [Fintype U] [Fintype V] in
theorem Isolated.disjoint (a : Isolated l t m) (w : Distinct m d) :
    Disjoint (spread m d) (t.image l) := by
  rw [disjoint_left]
  intro j k n
  obtain ⟨i,b,rfl⟩ := mem_image.mp n
  have p : l i ∉ d := fun x => (distinct_iff.mp w).2 _ x (by rw [a.fix _ b]; exact x)
  rcases spread_mem.mp k with ⟨y,e,f⟩ | g
  · exact p (a.only _ b y f ▸ e)
  exact p g

omit [Fintype U] [Fintype V] in
theorem Isolated.injection (a : Isolated l t m) :
    Set.InjOn (route l m) ↑(axes t d) ↔ Distinct m d := by
  refine ⟨fun y i p j q e => inr.inj
    (@y (.inr i) (inr_mem_disjSum.mpr p) (.inr j) (inr_mem_disjSum.mpr q) e),?_⟩
  intro w
  have b (i : U) (p : i ∈ t) (j : V ⊕ V) (y : j ∈ d.disjSum d) : l i ≠ pointer m j := by
    intro e
    exact disjoint_left.mp (a.disjoint w) (mem_image_of_mem (pointer m) y)
      (mem_image.mpr ⟨i,p,e⟩)
  rintro (i|i) p (j|j) q e
  · exact congrArg Sum.inl (a.inj (inl_mem_disjSum.mp p) (inl_mem_disjSum.mp q) e)
  · exact (b _ (inl_mem_disjSum.mp p) _ (inr_mem_disjSum.mp q) e).elim
  · exact (b _ (inl_mem_disjSum.mp q) _ (inr_mem_disjSum.mp p) e.symm).elim
  · exact congrArg Sum.inr (w (inr_mem_disjSum.mp p) (inr_mem_disjSum.mp q) e)

theorem Isolated.reg (a : Isolated l t m) (B : Matrix V V K) (d : Finset V) :
    Reg (copy l m B) (axes t d) ↔ Distinct m d ∧ Reg B (spread m d ∆ t.image l) := by
  rw [reg_fold (A := copy l m B) (j := route l m) (B := B) (fun _ _ _ _ => rfl),a.injection,route_image]
  exact and_congr_right fun w => by rw [symmDiff_eq_union (a.disjoint w)]

open Table
theorem copy_test {g : V → I} {T : Tables g K} {a : Heads g} {B A : Matrix V V K}
    (full : ∀ i, (T i).Good (a i)) (w : Physical (Table.join g T) (t.image l) B A)
    (e : Isolated l t (hub a)) :
    (∃ J, (Table.join g T).legal J ∧ Reg A (J ∆ t.image l) ∧
        (Table.join g T).fee J = cost (Table.join g T).q (t.image l)) ↔
    ∃ d, Reg (copy l (hub a) (tight (flipPrice (Table.join g T).q (t.image l)) B)) (axes t d) := by
  rw [equality_support full w]
  exact exists_congr fun d => (e.reg _ d).symm

end FastLDMI.Polar.Port
