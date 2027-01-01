import FastLDMI.TimeSplit.Rectangle

/-!
# Splitting an arbitrary inner width at the panel size

Every nonzero term of the inner product occurs in one slot of a
rectangular panel. Padding contributes zero, including a possible
final all-zero panel.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset

variable {k s : ℕ}

def chunk (L : Rect K n k) (g : ℕ) : Rect K n s :=
  Matrix.of fun i j => if h : s*g+j.val < k then L i ⟨s*g+j.val,h⟩ else 0

def place (h : 0 < s) (i : Fin k) :=
  (quotient s i,residue h i)

def offset (x : Fin (blocks k s) × Fin s) := s*x.1.val + x.2.val

theorem place_offset (h : 0 < s) (i : Fin k) : offset (place h i) = i.val :=
  Nat.div_add_mod i.val s

theorem offset_place (h : 0 < s) (x : Fin (blocks k s) × Fin s) (g : offset x < k) :
    place h ⟨offset x,g⟩ = x := by
  ext <;> simp [place,offset,quotient,residue,Nat.mul_add_div h,Nat.div_eq_of_lt x.2.isLt,
    Nat.mod_eq_of_lt x.2.isLt]

theorem padded_sum {F : Type} [AddCommMonoid F]
    (h : 0 < s) (f : Fin (blocks k s) → Fin s → F) (g : Fin k → F)
    (atSlot : ∀ i, f (quotient s i) (residue h i) = g i)
    (outside : ∀ x : Fin (blocks k s) × Fin s, k ≤ offset x → f x.1 x.2 = 0) :
    ∑ a, ∑ b, f a b = ∑ i, g i := by
  rw [← Fintype.sum_prod_type' f]
  rw [← sum_subset (filter_subset (fun x => offset (k:=k) (s:=s) x < k) univ) (by
    intro x _ e
    exact outside x (by simpa using e))]
  refine sum_bij' (fun x e => ⟨offset x,(mem_filter.mp e).2⟩) (fun i _ => place h i)
    (fun _ _ => mem_univ _) (fun i _ => mem_filter.mpr ⟨mem_univ _,by rw [place_offset]; exact i.isLt⟩)
    (fun x _ => offset_place h x _) (fun i _ => Fin.ext (place_offset h i)) ?_
  intro x e
  let i : Fin k := ⟨offset x,(mem_filter.mp e).2⟩
  have v := atSlot i
  change f (place h i).1 (place h i).2 = g i at v
  rwa [show place h i = x from offset_place h _ _] at v

theorem chunk_product (h : 0 < s) (L : Rect K n k) (R : Rect K k s) (i : Fin n) (j : Fin s) :
    ∑ g : Fin (blocks k s), ((chunk (s:=s) L g.val) * slice (b:=s) R g.val) i j = (L*R) i j := by
  simp only [Matrix.mul_apply]
  refine padded_sum h _ _ ?_ ?_
  · intro a
    rw [selected h]
    simp [chunk,quotient,residue,Nat.div_add_mod,a.isLt]
  · intro x e
    simp [chunk,show ¬s*x.1.val+x.2.val < k from Nat.not_lt.mpr e]

end
end FastLDMI.TimeSplit
