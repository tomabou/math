import NR15.Tier.Matching

/-!
Connectivity test. In a zero cut, the side containing a pair that
detects axes r,u must also contain the partner of r in each dummy
matching that avoids u.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype R]
  {A : I × Bool → R → F} {s d : Finset I} {r u v : R} {i j : I}

def Detect (A : I × Bool → R → F) (i : I) (r u : R) : Prop :=
  ∃ b : Bool, A (i,b) r ≠ 0 ∧ A (i,!b) r = 0 ∧ A (i,!b) u ≠ 0

omit [DecidableEq I] [Fintype R] in
theorem Pair.detect (p : Pair A i r u) : Detect A i r u := by
  obtain ⟨b,h,e⟩ := p.side
  exact ⟨b,by simp [h,axis],by simp [e,axis,p.diff],by simp [e,axis]⟩

structure Packed (A : I × Bool → R → F) : Prop where
  dense : Dense A
  size : 3 ≤ Fintype.card R
  odd : Fintype.card R % 2 = 1
  detect : ∀ i, ∃ r u, Detect A i r u

variable {key : Label I → ℤ}

def Quiet (A : I × Bool → R → F) (key : Label I → ℤ) (d : Finset I) :=
  ∀ x y, (standard A key).amount d x y = 0

theorem Packed.missing (p : Packed A) (r : R) : ∃ s, Matching A s (univ.erase r) := by
  apply p.dense.pack
  have h := p.odd
  have u := card_erase_add_one (mem_univ r)
  rw [card_univ] at u
  omega

theorem Quiet.cross (q : Quiet A key d) (p : Packed A)
    (hi : i ∈ d) (det : Detect A i r u) (matchU : Matching A s (univ.erase u)) :
    ∃ j ∈ d, j ∈ s ∧ ∃ b, A (j,b) r ≠ 0 := by
  obtain ⟨x,matchR⟩ := p.missing r
  obtain ⟨b,a,l,t⟩ := det
  have no : i ∉ s := fun m => t (matchU.avoid (notMem_erase _ _) i m (!b))
  have h := q x (insert i s)
  by_contra! n
  rw [Data.amount,sum_eq_single_of_mem i hi] at h
  · have e := (matchR.dual _).mpr a
    have f := (matchU.dual _).mpr t
    have g := not_not.mp (mt (matchR.dual _).mp (not_not.mpr l))
    rw [val_eq,(row_column A s i no).1,(row_column A s i no).2] at h
    cases b <;> simp only [Bool.not_true,Bool.not_false] at g
    · exact mul_ne_zero e f (by simpa [g] using h)
    · exact mul_ne_zero e (neg_ne_zero.mpr f) (by simpa [g] using h)
  · intro j hj ne
    by_contra nz
    have hy := (mem_insert.mp (support A key nz).2).resolve_left ne
    have van (b : Bool) : row A x (A (j,b)) = 0 :=
      not_not.mp (mt (matchR.dual _).mp (not_not.mpr (n j hj hy b)))
    exact nz (by simp [val_eq,van])

theorem Quiet.carries (q : Quiet A key d) (p : Packed A)
    (hi : i ∈ d) (a : Pair A i r u) (b : Pair A j r v) (n : u ≠ v) : j ∈ d := by
  let S := (univ : Finset R).erase u
  have m : v ∈ S := mem_erase.mpr ⟨n.symm,mem_univ _⟩
  have l : r ∈ S.erase v := mem_erase.mpr ⟨b.diff,mem_erase.mpr ⟨a.diff,mem_univ _⟩⟩
  obtain ⟨s,h⟩ := p.dense.pack ((S.erase v).erase r) (by
    have z := card_erase_add_one (mem_univ u)
    rw [card_univ] at z
    have a : S.card + 1 = Fintype.card R := z
    have := card_erase_add_one m
    have := card_erase_add_one l
    have := p.odd
    omega)
  have f : Matching A (insert j s) S := by
    have g := h.adjoin b.symm (by simp) (notMem_erase _ _)
    simpa only [insert_erase l,insert_erase m] using g
  obtain ⟨k,hk,g,c,hc⟩ := q.cross p hi a.detect f
  have e : k = j := (mem_insert.mp g).resolve_right
    (fun m => hc (h.avoid (notMem_erase _ _) _ m c))
  exact e ▸ hk

end NR15.Tier.Exterior
