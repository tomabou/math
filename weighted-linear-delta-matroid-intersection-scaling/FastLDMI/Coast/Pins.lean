import FastLDMI.Coast.Reorder

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

open Arms.TJ
variable {f : Site V K → V} {l r : List V}

variable {D : Finset V} {m : V → V}


structure Pins (h : V → V) (B : Matrix V V K) (s H D : Finset V) (m : V → V) : Prop where
  sparse : Sparse h B s D m
  free : ∀ i ∈ s, i ∈ D → i ∉ H
  remote : ∀ i ∈ s, i ∈ D → m i ∉ H
  other : ∀ i ∈ s, i ∈ D → h (m i) ≠ h i

structure Admitted (D : Finset V) (m : V → V) (A : Site V K) : Prop where
  zero : blank (erased D m A.zone) A.normal
  single : ∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 →
    ∀ j ∈ A.zone, j ∈ D → A.normal j ≠ 0 → j = i

namespace Pins
variable (w : Pins h B s H D m)
include w

omit [Fintype V] [DecidableEq V] in
theorem sub (n : t ⊆ s) : Pins h B t H D m where
  sparse := ⟨fun _ i v _ j => w.sparse.pair _ (n i) v _ (n j),
    fun _ i v _ j => w.sparse.row _ (n i) v _ (n j),
    fun _ i v _ j => w.sparse.apart _ (n i) v _ (n j)⟩
  free := fun _ i => w.free _ (n i)
  remote := fun _ i => w.remote _ (n i)
  other := fun _ i => w.other _ (n i)

omit [Fintype V] [DecidableEq V] in
theorem side (z : Mirror h q s) : Sparse q B s D m :=
  ⟨fun _ n v _ t k g => w.sparse.pair _ n v _ t k ((z.fiber _ n _).mpr g),
    w.sparse.row,w.sparse.apart⟩

omit [Fintype V] [DecidableEq V] in
theorem normal (v : Row B s X) (e : X.zone ⊆ s) (a : Alt B) :
    ∃ j ∉ X.zone, ∀ i ∈ X.zone, i ∈ D → X.normal i ≠ 0 → m i = j := by
  obtain ⟨j,y,k,n,t⟩ := v
  exact ⟨_,k,fun i o d p => (w.sparse.row i (e o) d j y
    (by rw [t _ o];exact mul_ne_zero p n)).symm⟩

theorem admit (u : X.zone.card ≤ 2 ∨ Row B s X) (e : X.zone ⊆ s) (a : Alt B)
    (v : Bright h B X) (z : Mirror h q X.zone) : Admitted D m X := by
  rcases u with k|k
  · have g (i) (n : i ∈ X.zone) (j) (o : j ∈ X.zone) : h j = h i := by
      obtain ⟨l,y,u⟩ := z.paired i n
      have w := v.whole _ n _ y
      have s : X.zone = {i,l} := (eq_of_subset_of_card_le
        (insert_subset n (singleton_subset_iff.mpr w)) (by simpa [u.symm] using k)).symm
      rw [s,mem_insert,mem_singleton] at o
      rcases o with rfl|rfl
      · rfl
      exact y
    refine ⟨?_,fun i n d _ j o b _ => w.sparse.pair i (e n) d j (e o) b (g _ n _ o)⟩
    intro i v
    obtain ⟨n,d,l⟩ := mem_filter.mp v
    exact (w.other i (e n) d (g i n _ l)).elim
  obtain ⟨j,n,l⟩ := w.normal k e a
  refine ⟨?_,fun i g v a k o p b => w.sparse.apart i (e g) v k (e o) p
    ((l k o p b).trans (l i g v a).symm)⟩
  intro i u
  obtain ⟨x,d,o⟩ := mem_filter.mp u
  exact by_contra fun t => n (l i x d t ▸ o)

end Pins


end
end FastLDMI.Coast
